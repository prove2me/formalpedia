-- Prove2me | Theorems.hex_c0.hex_98.Thm_TeleMetrology_eq_87
-- name    : TeleMetrology.eq_87
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:35.436485+00:00
-- url     : https://prove2.me/theorems/c098acda-f013-5d95-acfc-5e18f5034226
-- title:
--   Eq. (87): $p_{err}=[1-\tfrac12\|\mathcal E_0^{\otimes n}-\mathcal E_1^{\otimes n}\|_\diamond]/2$ in finite dimension (corrected: jointly teleportation-covariant pair)
-- statement:
--   Let $d\ge1$ and let $\mathcal E_0,\mathcal E_1:\mathbb C^d\to\mathbb C^{d'}$ be jointly teleportation-covariant channels. For every $n$,
--   $$p_{err}=\frac{1-\tfrac12\|\mathcal E_0^{\otimes n}-\mathcal E_1^{\otimes n}\|_\diamond}{2},\qquad\|\mathcal E_0^{\otimes n}-\mathcal E_1^{\otimes n}\|_\diamond=\sup_{\rho_{AB}}\|\mathcal E_0^{\otimes n}\otimes I_B(\rho_{AB})-\mathcal E_1^{\otimes n}\otimes I_B(\rho_{AB})\|_1,$$
--   and $D(\rho_{\mathcal E_0}^{\otimes n},\rho_{\mathcal E_1}^{\otimes n})=\tfrac12\|\mathcal E_0^{\otimes n}-\mathcal E_1^{\otimes n}\|_\diamond$.
--
--   Differences from the source:
--   - correction: E_0, E_1 teleportation-covariant, each with its own correction unitaries (Eq. (2), p. 2) → jointly teleportation-covariant pair: for each U one V with E_k(UρU†) = V E_k(ρ) V† for k = 0 and k = 1 (IsJointlyTeleCovariant ![E₀, E₁]; IsJointlyDispCovariant for bosonic channels); reason: evidence: Eq. (12) (PDF 3) uses 'the same Choi decomposition of Eq. (6)', one Λ̄ for both channels, which needs the same teleportation corrections. Counterexample to the printed statement: on a qutrit, E_0 = id and E_1 = conjugation by diag(1, −1, −1) are each covariant; one use on (|0⟩+|1⟩)/√2 discriminates them perfectly, so the diamond distance is 2 (p_err = 0 at n = 1), while the Choi trace distance is √8/3. Excluded cases: pairs whose correction unitaries differ; every pair the paper treats (Pauli, erasure, Gaussian channels with equal gain) satisfies the premise
--   - encoding: sup over input states ρ_AB with an arbitrary ancilla B (Eq. (86)) → supremum over finite ancillas B = ℂ^r and density matrices ρ_AB, in [0, ∞] (diamondDist); reason: every finite-dimensional ancilla is some ℂ^r; same value
--   - encoding: adaptive protocol P = {Λ_0, …, Λ_n} with dynamic registers a, b (Fig. 1, Eq. (25)); outputs averaged over measurement outcomes → Protocol d d' n: arbitrary finite register types per round, initial state ρ0 of register plus first probe, CPTP maps Λ i, final CPTP map Λfin to an arbitrary finite output; Λ_n = Λfin ∘ Λ (n−1); reason: Lean convention; every protocol of the paper is one of these and conversely
--   - encoding: qudit dimension d (implicitly ≥ 1) → hypothesis 0 < d; reason: at d = 0 there is no state, the protocol class is empty and the infimum or supremum takes a junk value
-- source:
--   S. Pirandola and C. Lupo, Ultimate Precision of Adaptive Noise Estimation, arXiv:1609.02160v3, Eq. (87), p. 15

import Mathlib
import Definitions.hex_98.hex_ba.Def_TeleMetrology_Finite

open scoped ENNReal

namespace TeleMetrology

/-- **Eq. (87)**, p. 15 (arXiv:1609.02160v3), with the joint teleportation-covariance
correction: for jointly teleportation-covariant channels `E₀, E₁ : ℂ^d → ℂ^{d'}` (`d ≥ 1`) and
every `n`, `p_err = [1 − ½‖E₀^{⊗n} − E₁^{⊗n}‖_⋄]/2`, the diamond norm being the supremum over
all finite ancillas and input states (Eq. (86)); equivalently the trace distance of the `n`-fold
Choi matrices equals half the diamond distance of the `n`-fold channels. -/
theorem eq_87 (d d' n : ℕ) (E₀ E₁ : Chan (Fin d) (Fin d')) (hd : 0 < d)
    (h₀ : IsCPTP E₀) (h₁ : IsCPTP E₁) (hcov : IsJointlyTeleCovariant ![E₀, E₁]) :
    perr E₀ E₁ n = (1 - (diamondDist (chanPow E₀ n) (chanPow E₁ n)).toReal / 2) / 2 ∧
    traceDistance (tensorPow (choi E₀) n) (tensorPow (choi E₁) n) =
      (diamondDist (chanPow E₀ n) (chanPow E₁ n)).toReal / 2 := by sorry

end TeleMetrology
