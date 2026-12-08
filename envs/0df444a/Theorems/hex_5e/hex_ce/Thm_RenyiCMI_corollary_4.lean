-- Prove2me | Theorems.hex_5e.hex_ce.Thm_RenyiCMI_corollary_4
-- name    : RenyiCMI.corollary_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:44.613187+00:00
-- url     : https://prove2.me/theorems/5ece9b22-34bc-532a-986c-5b79196611ff
-- title:
--   Corollary 4 (corrected: assumes $\operatorname{Tr}\exp\{\log\rho_{AC}+\log\rho_{BC}-\log\rho_C\}\le1$): Pinsker-like lower bound on $I(A;B|C)_\rho$
-- statement:
--   Let $\rho_{ABC}$ be a state with $\operatorname{Tr}\exp\{\log\rho_{AC}+\log\rho_{BC}-\log\rho_C\}\le1$ (implicit identities, support logarithms); this holds for every positive definite $\rho_{ABC}$ by Lieb's triple-matrix inequality. Then
--   $$I(A;B|C)_\rho\ge\tfrac14\big\|\rho_{ABC}-\exp\{\log\rho_{AC}+\log\rho_{BC}-\log\rho_C\}\big\|_1^2.\qquad(4.23)$$
--
--   Differences from the source:
--   - correction: (4.23) for every state ρ_ABC → (4.23) under the premise Tr exp{log ρ_AC + log ρ_BC − log ρ_C} ≤ 1; reason: false as printed under the paper's convention log 0 := 0: ρ_ABC = |000⟩⟨000| gives all logs 0, exp{…} = I_8, right side ¼‖|000⟩⟨000| − I_8‖₁² = 49/4 > 0 = I(A;B|C)_ρ; the proof's step (4.26) uses exactly Tr exp{…} ≤ 1, which holds for positive definite ρ (Lieb) — excluded cases: states with Tr exp{…} > 1 (all rank-deficient)
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: ‖X‖₁ and exp of a Hermitian operator → traceNorm X = Re Tr (X†X)^{1/2} (gpow), mexp = cfc Real.exp; reason: same values
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Corollary 4, p. 10 (PDF 10)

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

/-- **Corollary 4** (arXiv:1403.6102v6, p. 10, Eq. (4.23)), corrected. If
`Tr exp{log ρ_AC + log ρ_BC − log ρ_C} ≤ 1` (true for every positive definite `ρ_ABC` by Lieb's
triple-matrix inequality; it fails e.g. for `ρ = |000⟩⟨000|`, where the printed bound is false), then
`I(A;B|C)_ρ ≥ ¼ ‖ρ_ABC − exp{log ρ_AC + log ρ_BC − log ρ_C}‖₁²`. -/
theorem corollary_4 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (hE : (mexp (onAC B (mlog (margAC ρ)) + onBC A (mlog (margBC ρ)) - onC A B (mlog (margC ρ)))).trace.re ≤ 1) :
    (1 / 4 : ℝ) * traceNorm (ρ - mexp (onAC B (mlog (margAC ρ)) + onBC A (mlog (margBC ρ)) - onC A B (mlog (margC ρ)))) ^ 2 ≤ cmi ρ := by sorry

end RenyiCMI
