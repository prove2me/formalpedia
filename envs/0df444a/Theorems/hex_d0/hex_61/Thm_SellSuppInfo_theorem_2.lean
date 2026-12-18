-- Prove2me | Theorems.hex_d0.hex_61.Thm_SellSuppInfo_theorem_2
-- name    : SellSuppInfo.theorem_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:31:01.744611+00:00
-- url     : https://prove2.me/theorems/d061afaa-8f07-5db2-a549-5509865315a7
-- title:
--   Theorem 2 — f is convex and (P) reduces to (15); exclusion optimal iff ρH f′(0+) ≥ 1; a correction event forces service of the low type
-- statement:
--   Let $\mathcal T=\{\pi_L,\pi_H\}$ with $U(\pi_H)<U(\pi_L)<\bar U$, $\bar V_i=\bar U-U(\pi_i)$.
--
--   (i) $f$ is convex on $[0,\bar V_L]$, the minimum in (14) is attained at every $z\in[0,\bar V_L]$, and for every $\rho_H\in(0,1)$ the data broker's problem reduces to $\max_{z\in[0,\bar V_L]}z-\rho_Hf(z)$ (15): the maximum is attained; every optimal menu has $z=V_L(\sigma_L)\in[0,\bar V_L]$ maximizing (15), with revenue $\rho_H\bar V_H+z-\rho_Hf(z)$; and every maximizer $z$ of (15) is $V_L(\sigma_L)$ for some optimal menu.
--
--   (ii) $(f(z)-f(0))/z\to f'(0+)$ as $z\to0^+$, and for every $\rho_H\in(0,1)$, excluding the low type is optimal if and only if $\rho_Hf'(0+)\ge1$.
--
--   (iii) For every interim-action selection: if there are a state $\omega$ and messages $s_L\in\pi_L$, $s_H\in\pi_H$ with $\lambda(s_L(\omega)\cap s_H(\omega))>0$, $a(s_L)\ne a^*(\omega)$, and $a^*(\omega)$ the unique optimal action at the posterior of $s_H$, then for every $\rho_H\in(0,1)$ the low type receives valuable supplemental information, $V_L(\sigma_L)>0$, in every optimal menu.
--
--   Differences from the source:
--   - encoding: signals as finite partitions of Ω × [0,1] into (Lebesgue) measurable messages; U(π) = Σ µ(s) u(s) with posteriors µ(ω|s) → Signal: Finset of nonempty sets with Borel-measurable sections partitioning Ω × unitInterval; U(π) = Σ_s max_a Σ_ω µ0(ω) µ(s|ω) u(a,ω), the join value (7) summed over all pairs; reason: Lean convention; µ(s)·u(s) equals the unnormalized max for µ(s) > 0, null messages and null intersections contribute 0 as in (4) and (7); a Lebesgue-measurable message agrees with a Borel one up to a null set and every value depends on messages only through the measures of their sections, so restricting to Borel messages changes no value; same instances
--   - reading: the data broker's problem reduces to max_{z∈[0,V̄L]} z − ρH f(z) (15) → (15) attains its max; every optimal menu's VL(σL) maximizes (15) with revenue ρH·V̄H + z − ρH f(z); every maximizer is VL(σL) of an optimal menu; reason: the reduction of the proof, Step 3 (p. 44) and p. 22 (tH = V̄H − VH(σL) + VL(σL)); the constant ρH·V̄H is implicit in the paper
--   - reading: f(z) = min ... (14), 'well defined' in prose (p. 24) → attainment of (14) on [0, V̄L] stated as a conclusion of (i); reason: the paper writes min and asserts existence on p. 24; the reduction uses the minimizer
--   - encoding: f′(0+) → fRightDeriv0 = inf_{0<z≤V̄L} (f(z) − f(0))/z, with Tendsto of the difference quotient to it as z → 0+ stated in (ii); reason: explicit right derivative; avoids derivWithin's junk value
--   - reading: excluding the low type; the low type receives valuable supplemental information → some optimal menu has V(σL | πL) = 0; V(σL | πL) > 0; reason: p. 24 and the proof of (iii) (p. 45): exclusion means her signal has no value to her
--   - reading: an event of positive probability on which the low type takes a suboptimal action while the high type takes the correct, uniquely optimal action → ∃ ω, sL ∈ πL, sH ∈ πH with λ(sL(ω) ∩ sH(ω)) > 0, a(sL) ≠ a*(ω), a*(ω) the strict maximizer of the expected payoff at sH; for every interim-action selection a; reason: the hypothesis as made precise in the proof (p. 44); with finitely many messages and states any such event contains such a triple
-- source:
--   Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3, Theorem 2, p. 24

import Mathlib
import Definitions.hex_58.hex_83.Def_SellSuppInfo_Model
import Definitions.hex_38.hex_55.Def_SellSuppInfo_TwoType

namespace SellSuppInfo

open Filter Topology

/-- **Theorem 2** (Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3, Theorem 2,
p. 24). Let `T = {πL, πH}` with `U(πH) < U(πL) < Ū`, and write `V̄_i = Ū − U(π_i)`.

(i) `f` is convex on `[0, V̄_L]`, the minimum in (14) is attained for every `z ∈ [0, V̄_L]`, and
for every `ρH ∈ (0,1)` the data broker's problem (P) reduces to `max_{z∈[0,V̄_L]} z − ρH f(z)`
(15): the maximum in (15) is attained; every optimal menu has `z = V_L(σL) ∈ [0, V̄_L]`
maximizing (15) and revenue `ρH V̄_H + (z − ρH f(z))`; and every maximizer `z` of (15) is
`V_L(σL)` of some optimal menu.

(ii) `(f(z) − f(0))/z → f′(0+)` as `z → 0+`, and for every `ρH ∈ (0,1)`, excluding the low type
(`V_L(σL) = 0` in some optimal menu) is optimal if and only if `ρH f′(0+) ≥ 1`.

(iii) For every interim-action selection `a`: if there are a state `ω` and messages
`sL ∈ πL`, `sH ∈ πH` with `λ(sL(ω) ∩ sH(ω)) > 0`, `a(sL) ≠ a*(ω)`, and `a*(ω)` the unique
optimal action at the posterior of `sH`, then for every `ρH ∈ (0,1)` the low type receives
valuable supplemental information, `V_L(σL) > 0`, in every optimal menu.

**Formalization Note.** "Reduces to (15)" is stated as the value identity and the two-way
correspondence between optimal menus and maximizers of (15) (proof, Step 3, p. 44); the
additive constant `ρH V̄_H` is the high type's full-information price, implicit on p. 22. The
attainment of the minimum in (14) is asserted in prose on p. 24 ("`f` is well defined") and is
stated as part of (i). `f′(0+)` is `fRightDeriv0`, and (ii) states that it is the right limit
of the difference quotient. The hypothesis of (iii) is the one made precise in its proof (p. 44);
"uniquely optimal conditional on her private message" is the strict inequality for every other
action at `sH`, in unnormalized form. -/
theorem theorem_2 {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)
    (πL πH : Signal Ω) (hHL : U D πH < U D πL) (hL : U D πL < Ubar D) :
    -- (i)
    (ConvexOn ℝ (Set.Icc 0 (Vbar D πL)) (fTwo D πL πH) ∧
      (∀ z ∈ Set.Icc 0 (Vbar D πL), ∃ σ : Signal Ω,
        V D σ πL = z ∧ V D σ πL ≤ V D σ πH ∧ V D σ πH = fTwo D πL πH z) ∧
      ∀ ρH : ℝ, 0 < ρH → ρH < 1 →
        (∃ z ∈ Set.Icc 0 (Vbar D πL), IsMaxOn (objective15 D πL πH ρH) (Set.Icc 0 (Vbar D πL)) z) ∧
        (∀ m : Menu2 Ω, IsOptimalMenu D πL πH ρH m →
          V D m.σL πL ∈ Set.Icc 0 (Vbar D πL) ∧
          IsMaxOn (objective15 D πL πH ρH) (Set.Icc 0 (Vbar D πL)) (V D m.σL πL) ∧
          revenue ρH m = ρH * Vbar D πH + objective15 D πL πH ρH (V D m.σL πL)) ∧
        (∀ z ∈ Set.Icc 0 (Vbar D πL),
          IsMaxOn (objective15 D πL πH ρH) (Set.Icc 0 (Vbar D πL)) z →
            ∃ m : Menu2 Ω, IsOptimalMenu D πL πH ρH m ∧ V D m.σL πL = z)) ∧
    -- (ii)
    (Tendsto (fun z => (fTwo D πL πH z - fTwo D πL πH 0) / z) (𝓝[>] 0)
        (𝓝 (fRightDeriv0 D πL πH)) ∧
      ∀ ρH : ℝ, 0 < ρH → ρH < 1 →
        (ExclusionOptimal D πL πH ρH ↔ 1 ≤ ρH * fRightDeriv0 D πL πH)) ∧
    -- (iii)
    (∀ a : Set (Ω × unitInterval) → A, IsInterimSelection D a →
      (∃ ω : Ω, ∃ sL ∈ πL.msgs, ∃ sH ∈ πH.msgs,
        0 < condProb (sL ∩ sH) ω ∧ a sL ≠ D.aStar ω ∧
        ∀ b : A, b ≠ D.aStar ω → payoffAt D sH b < payoffAt D sH (D.aStar ω)) →
      ∀ ρH : ℝ, 0 < ρH → ρH < 1 →
        ∀ m : Menu2 Ω, IsOptimalMenu D πL πH ρH m → 0 < V D m.σL πL) := by sorry

end SellSuppInfo
