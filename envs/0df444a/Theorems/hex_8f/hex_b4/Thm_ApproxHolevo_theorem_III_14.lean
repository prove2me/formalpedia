-- Prove2me | Theorems.hex_8f.hex_b4.Thm_ApproxHolevo_theorem_III_14
-- name    : ApproxHolevo.theorem_III_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:41.295481+00:00
-- url     : https://prove2.me/theorems/8fb47367-00bd-5b38-b365-83adcaba96f4
-- title:
--   Theorem III.14: $C(\mathcal N)\le\max_{\{p_X(x),\psi^x\}}[H(FE)_\xi-H(E|X)_\xi]+2\varepsilon\log|E|+g(\varepsilon)$ with $\varepsilon=\mathrm{Had}_{\deg}(\mathcal N)$
-- statement:
--   Let $\mathcal N:A\to B$ be a quantum channel with Stinespring dilation $V:A\to B\otimes E$ ($\mathcal N=\operatorname{Tr}_E(V\cdot V^\dagger)$, $\mathcal N^c=\operatorname{Tr}_B(V\cdot V^\dagger)$), set $\varepsilon=\mathrm{Had}_{\deg}(\mathcal N)$ and let $\mathcal D:B\to E$ be the entanglement-breaking channel achieving the minimum in Definition III.12. Then
--   $$C(\mathcal N)\le\max_{\{p_X(x),\psi^x\}}\big[H(FE)_\xi-H(E|X)_\xi\big]+\big(2\varepsilon\log|E|+g(\varepsilon)\big),$$
--   where $\xi_{XFE}=\sum_xp_X(x)|x\rangle\langle x|_X\otimes(\mathcal U^{\mathcal D}_{B\to FE}\circ\mathcal N_{A\to B})(\psi^x_A)$, $\mathcal U^{\mathcal D}$ is a Stinespring dilation of $\mathcal D$ and $\{\psi^x_A\}$ are pure states. The Lean statement has two parts: (i) an entanglement-breaking $\mathcal D:B\to E$ with $\frac12\|\mathcal N^c-\mathcal D\circ\mathcal N\|_\diamond=\mathrm{Had}_{\deg}(\mathcal N)$ exists; (ii) the bound holds for every entanglement-breaking channel $\mathcal D:B\to E$, every $\varepsilon\in[0,1]$ with $\frac12\|\mathcal N^c-\mathcal D\circ\mathcal N\|_\diamond\le\varepsilon$, and every Stinespring dilation $W:B\to E\otimes F$ of $\mathcal D$.
--
--   Differences from the source:
--   - reading: "D the entanglement-breaking channel achieving the minimum in Definition III.12" → conjunct (i) asserts that the minimum is attained; reason: the theorem presupposes the minimizer
--   - generalization: the bound for ε = Had_deg(N) and the minimizing D → the bound for every entanglement-breaking D, every ε ∈ [0,1] with ½‖N^c − D ∘ N‖⋄ ≤ ε and every dilation of D; reason: the proof uses only the closeness (B2) and entanglement breaking; ε = Had_deg(N) with the D of (i) is the printed claim
--   - encoding: a channel N with environment E (Had_deg and |E| refer to a fixed dilation) → N given by its Stinespring isometry V : A → B ⊗ E; reason: Definition III.12 fixes the dilation
--   - encoding: max over pure-state ensembles {p_X(x), ψ^x} → real sSup over finite pure ensembles (alphabets Fin m); reason: the set is bounded (by log |E||F|) and nonempty; an upper bound through the supremum is the same bound as through the attained maximum
--   - encoding: U^D_{B→FE}, ξ on X ⊗ F ⊗ E → W : B → E ⊗ F with D = Tr_F(W·W†), ξ on X ⊗ (E ⊗ F); reason: order of tensor factors only
--   - encoding: finite-dimensional systems and quantum channels (linear CPTP maps) → matrices indexed by finite types; channels as maps on matrices with a Kraus form; reason: same objects up to a choice of basis; a Kraus form is equivalent to linear CPTP (Choi)
--   - encoding: C(N) = lim_{n→∞} χ(N^{⊗n})/n (Eq. (7)) → capC N = sup_{n ≥ 1} χ(N^{⊗n})/n; reason: χ is superadditive, so by Fekete the limit exists and equals the supremum
--   - encoding: ‖Φ‖⋄ = max over X_{A′A} of ‖(id ⊗ Φ)X‖₁/‖X‖₁ → real sSup of the ratios over nonzero X with reference A′ = A, unhalved; reason: for a linear map the ratios are bounded and the maximum is attained
--   - reading: quantum systems A (finite-dimensional Hilbert spaces carrying states) → A nonempty ([Nonempty A]); reason: states exist only for dim H_A ≥ 1; for a 0-dimensional A the statement degenerates (the SDP feasible set is all of ℝ, resp. the channel divergence and χ over an empty set of states are −∞ / 0) and is not the paper's claim
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Theorem III.14, p. 10

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_55.hex_82.Def_ApproxHolevo_Entropic
import Definitions.hex_5a.hex_c8.Def_ApproxHolevo_EBHadamard

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Theorem III.14**, arXiv:1709.01111v3, p. 10. For a channel `N : A → B` with Stinespring
dilation `V : A → B ⊗ E` (`N = Tr_E(V · V†)`, `N^c = Tr_B(V · V†)`), set `ε = Had_deg(N)` and let
`D : B → E` be the entanglement-breaking channel achieving the minimum in Definition III.12. Then
`C(N) ≤ max_{{p_X(x), ψˣ}} [H(FE)_ξ − H(E|X)_ξ] + (2ε log|E| + g(ε))`, where
`ξ_{XFE} = ∑ₓ p_X(x)|x⟩⟨x|_X ⊗ (U^D_{B→FE} ∘ N)(ψˣ_A)`, `U^D` a Stinespring dilation of `D` and
`{ψˣ_A}` pure states.
Stated as: (i) the minimum is attained by an entanglement-breaking `D`; (ii) the bound holds for
every entanglement-breaking `D` within any `ε ∈ [0, 1]` of `N^c` and every dilation `W` of `D`
(the maximum written as a supremum over finite pure ensembles). -/
theorem theorem_III_14 {A B E : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] (V : Matrix (B × E) A ℂ) (hV : IsIsometry V) :
    (∃ D : Matrix B B ℂ → Matrix E E ℂ, IsChannel D ∧ IsEntanglementBreaking D ∧
      (1 / 2 : ℝ) * dnorm (complMap V - D ∘ stineMap V) = hadDegParam V) ∧
    (∀ D : Matrix B B ℂ → Matrix E E ℂ, IsChannel D → IsEntanglementBreaking D →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → (1 / 2 : ℝ) * dnorm (complMap V - D ∘ stineMap V) ≤ ε →
      ∀ (F : Type) [Fintype F] [DecidableEq F] (W : Matrix (E × F) B ℂ), IsStinespring W D →
        capC (stineMap V) ≤
          sSup {c : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ψ : Fin m → Matrix A A ℂ),
            IsProbVec p ∧ (∀ x, IsPureState (ψ x)) ∧
            c = entEF (cqState p (fun x => W * stineMap V (ψ x) * Wᴴ)) -
              condEntE_X (cqState p (fun x => W * stineMap V (ψ x) * Wᴴ))} +
          (2 * ε * Real.logb 2 (Fintype.card E) + g ε)) := by sorry

end ApproxHolevo
