-- Prove2me | Theorems.hex_6f.hex_03.Thm_DisjointSubsys_theorem_1
-- name    : DisjointSubsys.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:06.593906+00:00
-- url     : https://prove2.me/theorems/6f0381fd-ef97-52f1-9b4a-9890f9ed4cb1
-- title:
--   Theorem 1 (corrected: probability $\ge1-\epsilon-C\,D_a/D_b$) — thermalization timescale (3.16) for $m$ equal disjoint intervals
-- statement:
--   **Theorem 1** (Thermalization timescale). For every $m\ge1$ and $\delta>0$ there is a constant $C\ge0$, depending only on $m$ and $\delta$, such that the following holds. Let $q\ge2$; let $A$ consist of $m$ intervals of $n_a\ge1$ qudits alternating with $m$ intervals of $n_b>n_a$ qudits on a ring of $n=m(n_a+n_b)$ (even) qudits, at an arbitrary position; $n_A=mn_a$, $D_a=q^{n_a}$, $D_b=q^{n_b}$, $D_A=q^{n_A}$. Let $|\varphi\rangle$ be any unit initial vector and $\epsilon>0$. After a time $t\ge1$ with
--   $$t-1\ge\max\left\{\left\lceil\frac1{\ln\frac{q^2+1}{2q}}\Big(\frac{n_A}{2m}\ln q+\frac12\ln\frac1{\ln(1+4\delta^2\epsilon)}+\frac12\ln m\Big)\right\rceil,\ \left\lceil\frac{n_A}{2m}\,\frac{\ln q}{\ln\frac{q^2+1}{2q}}\right\rceil\right\}\qquad(3.16)$$
--   we have
--   $$\Pr_{U_t\sim\nu_t}\Big(D\big(\rho_A(U_t),I_A/D_A\big)\ge\delta\Big)\le\epsilon+C\,\frac{D_a}{D_b},$$
--   that is, on at least a $1-\epsilon-C\,D_a/D_b$ fraction of random quantum circuits the subsystem is $\delta$-close to the maximally mixed state $I_A/D_A$.
--
--   Differences from the source:
--   - correction: 'on at least a 1 − ϵ fraction of random quantum circuits' → Pr[D(ρ_A(U_t), I_A/D_A) ≥ δ] ≤ ϵ + C·D_a/D_b with C ≥ 0 depending only on m and δ (chosen before q, n_a, n_b, the position, φ, ϵ, t); reason: the printed bound is false: q = 2, m = 1, n_a = 1, n_b = 3 (n = 4), δ = 0.01, ϵ = 1/2 give a finite threshold (3.16), and as t → ∞ the brickwork law tends to Haar measure on U(16), under which Pr[D(ρ_A, I/2) < 0.01] = O(δ³) ≪ 1/2. The paper's own proof ends with Pr[D ≥ δ] ≤ ϵ + O(D_a/D_b) ((3.20)-(3.22), p. 27), the constant independent of q and depending on the diagram count (p. 26) and, through the division by 4δ² in (3.21), on δ. See DISPROOF.md
--   - reading: 'subsystems with n_a < n_b' → A = m equal intervals of n_a qudits alternating with m equal intervals of n_b qudits (n = m(n_a + n_b)), any base site r; reason: Theorem 1 is derived from Lemma 3, whose setting is m equal A-intervals and m equal B-intervals (p. 26)
--   - encoding: δ-close: D < δ → the bound on the probability of the complementary event D ≥ δ; reason: same statement; the proof (3.20) bounds Pr[D ≥ δ]
--   - encoding: n_A/(2m) → (m·n_a)/(2m) written with n_A = m·n_a; reason: n_A = m n_a for equal intervals
--   - encoding: t − 1 ≥ max{⌈T₁⌉, ⌈T₂⌉} with t the depth → t : ℕ, 1 ≤ t, (t : ℝ) − 1 ≥ max (⌈T₁⌉ : ℝ) (⌈T₂⌉ : ℝ) with Int.ceil; reason: same condition; the ceilings are kept
--   - encoding: ϵ unconstrained → 0 < ϵ; reason: (3.16) contains ln(1/ln(1 + 4δ²ϵ)), which is undefined for ϵ ≤ 0 (ln 1 = 0 at ϵ = 0, a non-positive argument for ϵ < 0); the condition only excludes inputs where the threshold is undefined
--   - encoding: probabilities and expectations over U_t ∼ ν_t, ν_t the law of the depth-t brickwork circuit → the gate law gateLaw q n t (independent Haar gates on U(q²), product measure) and the circuit brickwork g; reason: ν_t is by Definition 1 the pushforward of this product measure under g ↦ brickwork g; Pr/E over U_t ∼ ν_t equal Pr/E over g of the same event/integrand composed with brickwork
-- source:
--   Fan, Hunter-Jones, Karch, Kum, Mittal, Quantum Complexity Dynamics for Disjoint Subsystems, arXiv:2609.00126v1, Theorem 1, p. 26

import Mathlib
import Definitions.hex_c6.hex_b0.Def_DisjointSubsys_States
import Definitions.hex_43.hex_7c.Def_DisjointSubsys_Brickwork
import Definitions.hex_c9.hex_ff.Def_DisjointSubsys_Subsystem

noncomputable section

namespace DisjointSubsys

open MeasureTheory

/-- **Theorem 1** (Thermalization timescale; arXiv:2609.00126v1, p. 26, Eq. (3.16)), corrected
probability bound `1 − ϵ − C·D_a/D_b` (the printed `1 − ϵ` is false).
For every `m ≥ 1` and `δ > 0` there is `C ≥ 0` (depending on `m` and `δ` only) such that for every
`q ≥ 2`, every `m` equal `A`-intervals of `n_a ≥ 1` qudits alternating with `m` equal
`B`-intervals of `n_b > n_a` qudits on a ring of `n = m(n_a + n_b)` (even) qudits at any position
`r`, every unit initial vector `φ`, every `ϵ > 0` and every depth `t ≥ 1` with
`t − 1 ≥ max{⌈(1/ln((q²+1)/(2q)))((n_A/(2m)) ln q + ½ ln(1/ln(1+4δ²ϵ)) + ½ ln m)⌉,
⌈(n_A/(2m)) ln q / ln((q²+1)/(2q))⌉}` (`n_A = m n_a`):
`Pr_{U_t∼ν_t}[D(ρ_A(U_t), I_A/D_A) ≥ δ] ≤ ϵ + C · D_a/D_b`, i.e. `ρ_A(U_t)` is `δ`-close to
`I_A/D_A` on at least a `1 − ϵ − C·D_a/D_b` fraction of circuits. -/
theorem theorem_1 : ∀ m : ℕ, 1 ≤ m → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q na nb : ℕ), 2 ≤ q → 1 ≤ na → na < nb → Even (m * (na + nb)) →
    ∀ (r : Fin (m * (na + nb))) (φ : Config q (m * (na + nb)) → ℂ), IsUnitVec φ →
    ∀ ε : ℝ, 0 < ε → ∀ t : ℕ, 1 ≤ t →
      max (((⌈(1 / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) *
              (((m * na : ℕ) : ℝ) / (2 * m) * Real.log q +
                1 / 2 * Real.log (1 / Real.log (1 + 4 * δ ^ 2 * ε)) +
                1 / 2 * Real.log m)⌉ : ℤ) : ℝ))
          (((⌈((m * na : ℕ) : ℝ) / (2 * m) * Real.log q /
              Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))⌉ : ℤ) : ℝ)) ≤ (t : ℝ) - 1 →
      (gateLaw q (m * (na + nb)) t
          {g | δ ≤ traceDistance (rhoA (equalSubsystem m na nb r) (brickwork g) φ)
                (maxMixed (equalSubsystem m na nb r → Fin q))}).toReal ≤
        ε + C * ((q : ℝ) ^ na / (q : ℝ) ^ nb) := by sorry

end DisjointSubsys
