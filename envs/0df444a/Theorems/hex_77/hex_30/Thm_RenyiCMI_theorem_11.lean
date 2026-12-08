-- Prove2me | Theorems.hex_77.hex_30.Thm_RenyiCMI_theorem_11
-- name    : RenyiCMI.theorem_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:54:02.551164+00:00
-- url     : https://prove2.me/theorems/77309458-e90c-5045-9996-481b927bf75a
-- title:
--   Theorem 11: $\lim_{\alpha\to1}I_\alpha(A;B|C)_\rho=I(A;B|C)_\rho$ for positive definite $\rho_{ABC}$
-- statement:
--   Let $\rho_{ABC}$ be a positive definite state. Then the Rényi conditional mutual information of Definition 7, $I_\alpha(A;B|C)_\rho=\inf_{\sigma_{BC}}\Delta_\alpha(\rho_{ABC},\rho_{AC},\rho_C,\sigma_{BC})$ (infimum over all states $\sigma_{BC}$ with $\operatorname{supp}\rho_{ABC}\subseteq\operatorname{supp}(I_A\otimes\sigma_{BC})$), converges to $I(A;B|C)_\rho$ as $\alpha\to1$ (two-sided, $\alpha\ne1$):
--   $$\lim_{\alpha\to1}I_\alpha(A;B|C)_\rho=I(A;B|C)_\rho.\qquad(5.22)$$
--
--   Differences from the source:
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: S(H)++ → Matrix.PosDef together with WildeQIT.IsDensityOperator; reason: the same set (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
--   - encoding: lim_{α→1} → Tendsto … (𝓝[≠] 1) (𝓝 …) in EReal; reason: the paper's limit is two-sided with α ≠ 1; the limit value is real
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Theorem 11, p. 16 (PDF 16)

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

/-- **Theorem 11** (arXiv:1403.6102v6, p. 16, Eq. (5.22)). For a positive definite tripartite
state `ρ_ABC`, the Rényi conditional mutual information of Definition 7 converges to the conditional
mutual information as `α → 1` (two-sided, `α ≠ 1`). -/
theorem theorem_11 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (hpd : ρ.PosDef) :
    Tendsto (fun α => renyiCMI ρ α) (𝓝[≠] 1) (𝓝 ((cmi ρ : ℝ) : EReal)) := by sorry

end RenyiCMI
