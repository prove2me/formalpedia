-- Prove2me | Theorems.hex_b5.hex_98.Thm_RenyiCMI_theorem_33
-- name    : RenyiCMI.theorem_33
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:55:05.294489+00:00
-- url     : https://prove2.me/theorems/b598925a-29b0-5e3d-a2d9-bde337bb751c
-- title:
--   Theorem 33 (corrected: for $\alpha>1$ assumes $\psi_{BC}$ and $\psi_{AD}$ positive definite): duality $\tilde I_\alpha(A;B|C)_\psi=\tilde I_\alpha(B;A|D)_\psi$ for pure $\psi_{ABCD}$
-- statement:
--   For every pure four-party state $\psi_{ABCD}$ and every $\alpha\in(0,1)\cup(1,\infty)$ such that $\alpha<1$, or $\alpha>1$ and the marginals $\psi_{BC}$ and $\psi_{AD}$ (which carry the optimized $\sigma$ on the two sides) are positive definite,
--   $$\tilde I_\alpha(A;B|C)_\psi=\tilde I_\alpha(B;A|D)_\psi,\qquad(7.20)$$
--   both sides being Definition 19 ($\inf_{\sigma}\sup_{\omega}\tilde\Delta_\alpha$ over states obeying (4.3)), on the right for $\psi_{ABD}$ with $B$ first, $A$ second and $D$ conditioning.
--
--   Differences from the source:
--   - correction: (7.20) for every pure ψ_ABCD and every α ∈ (0,1) ∪ (1,∞) → (7.20) when α < 1, or α > 1 and (margBC ψ_ABC).PosDef ∧ (margBC ψ_BAD).PosDef; reason: counterexample at α = 2: D trivial, ψ_ABC a random pure state on three qubits (DISPROOF.md, seed 1): a feasible σ_BC supported on the rank-2 support of ψ_BC gives sup_ω Δ̃_2 = 0.4916 (grid over the Bloch ball), while Ĩ_2(B;A|D)_ψ = 0.5238 (convex minimum over σ_A, interior); the proof's transpose correspondence σ_BC ↔ σ_AD^T (7.35) needs σ to live on supp ψ_BC ≅ supp ψ_AD; with ψ_BC and ψ_AD positive definite the sup-inf values of the two sides agree to 1e-9 on random 2×2×2×2 states; α < 1 kept as printed (no counterexample) — excluded cases: α > 1 with ψ_BC or ψ_AD rank-deficient
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: pure state ψ_ABCD and Ĩ_α(B;A|D)_ψ → unit vector ψ : A × B × C × D → ℂ; sandwichedRenyiCMI (psiABC ψ) and sandwichedRenyiCMI (psiBAD ψ); reason: Definition 19 with B in the first slot and D conditioning; same quantities
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Theorem 33, p. 27 (PDF 27)

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_15.hex_c5.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy
import Definitions.hex_3d.hex_33.Def_RenyiCMI_Basic
import Definitions.hex_dd.hex_4b.Def_RenyiCMI_Core
import Definitions.hex_9b.hex_f3.Def_RenyiCMI_Optimized

namespace RenyiCMI

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

/-- **Theorem 33** (arXiv:1403.6102v6, p. 27, Eq. (7.20)), corrected for `α > 1`. For a pure
four-party state `ψ_ABCD` and `α ∈ (0,1) ∪ (1,∞)`, `Ĩ_α(A;B|C)_ψ = Ĩ_α(B;A|D)_ψ` (Definition 19 on
both sides), provided `α < 1`, or `α > 1` and the marginals `ψ_BC` and `ψ_AD` that carry the
optimized `σ` are positive definite. -/
theorem theorem_33 {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (ψ : A × B × C × D → ℂ) (hψ : IsUnitVec ψ) (α : ℝ) (hα : α ∈ Set.Ioo 0 1 ∪ Set.Ioi 1)
    (hcorr : α < 1 ∨ ((margBC (psiABC ψ)).PosDef ∧ (margBC (psiBAD ψ)).PosDef)) :
    sandwichedRenyiCMI (psiABC ψ) α = sandwichedRenyiCMI (psiBAD ψ) α := by sorry

end RenyiCMI
