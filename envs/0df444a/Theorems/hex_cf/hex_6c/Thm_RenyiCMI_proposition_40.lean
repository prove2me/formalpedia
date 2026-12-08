-- Prove2me | Theorems.hex_cf.hex_6c.Thm_RenyiCMI_proposition_40
-- name    : RenyiCMI.proposition_40
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:53:54.148516+00:00
-- url     : https://prove2.me/theorems/cf6c2bfa-8ac2-51ee-a5a2-e0c59ab64649
-- title:
--   Proposition 40: $I''_\alpha\le I_\alpha(A;BC),I_\alpha(B;AC)$ and $\tilde I''_\alpha\le\tilde I_\alpha(A;BC),\tilde I_\alpha(B;AC)$
-- statement:
--   For every state $\rho_{ABC}$: $I''_\alpha(A;B|C)_\rho\le I_\alpha(A;BC)_\rho$ and $I''_\alpha(A;B|C)_\rho\le I_\alpha(B;AC)_\rho$ for $\alpha\in[0,1)\cup(1,\infty)$ (F.26)-(F.27); $\tilde I''_\alpha(A;B|C)_\rho\le\tilde I_\alpha(A;BC)_\rho$ and $\tilde I''_\alpha(A;B|C)_\rho\le\tilde I_\alpha(B;AC)_\rho$ for $\alpha\in(0,1)\cup(1,\infty)$ (F.28)-(F.29). Here $I_\alpha(A;BC)_\rho=\min_{\sigma_{BC}}D_\alpha(\rho_{ABC}\|\rho_A\otimes\sigma_{BC})$ (1.11) and $\tilde I_\alpha(A;BC)_\rho=\inf_{\sigma_{BC}}\tilde D_\alpha(\rho_{ABC}\|\rho_A\otimes\sigma_{BC})$ (F.34).
--
--   Differences from the source:
--   - reading: (F.34) Ĩ_α(A;B) = inf_σ (α−1)⁻¹ log Tr[(ρ_A ⊗ σ_B)^{(1−α)/2α} ρ_AB (ρ_A ⊗ σ_B)^{(1−α)/2α}]^α → inf over states σ of D̃_α(ρ ‖ ρ_A ⊗ σ) with the +∞ off-support rule of (2.4); reason: the standard sandwiched mutual information the paper cites ([72, 26, 15]); equal to the formula on every σ with supp ρ ⊆ supp(ρ_A ⊗ σ), the analogue of (1.11) with D_α
--   - encoding: min over σ_BC in (1.11) → EReal ⨅ over all states σ_BC of petzRenyi; reason: the infimum is attained (compactness); off-support states contribute +∞
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Proposition 40, p. 47 (PDF 47)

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

/-- **Proposition 40** (arXiv:1403.6102v6, p. 47, Eqs. (F.26)-(F.29)). For every state `ρ_ABC`:
`I''_α ≤ I_α(A;BC)_ρ` and `I''_α ≤ I_α(B;AC)_ρ` for `α ∈ [0,1) ∪ (1,∞)`, and
`Ĩ''_α ≤ Ĩ_α(A;BC)_ρ` and `Ĩ''_α ≤ Ĩ_α(B;AC)_ρ` for `α ∈ (0,1) ∪ (1,∞)`. -/
theorem proposition_40 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    (∀ α ∈ Set.Ico (0 : ℝ) 1 ∪ Set.Ioi 1,
      renyiCMIpp ρ α ≤ mutualInfoA_BC ρ α ∧ renyiCMIpp ρ α ≤ mutualInfoB_AC ρ α) ∧
    (∀ α ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi 1,
      sandwichedRenyiCMIpp ρ α ≤ sandMutualInfoA_BC ρ α ∧
        sandwichedRenyiCMIpp ρ α ≤ sandMutualInfoB_AC ρ α) := by sorry

end RenyiCMI
