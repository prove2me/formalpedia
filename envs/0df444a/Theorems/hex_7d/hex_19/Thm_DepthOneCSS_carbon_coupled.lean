-- Prove2me | Theorems.hex_7d.hex_19.Thm_DepthOneCSS_carbon_coupled
-- name    : DepthOneCSS.carbon_coupled
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:15.730321+00:00
-- url     : https://prove2.me/theorems/7d19e5bb-747c-5337-a02f-104a485ea23b
-- title:
--   Carbon code from the frozen cube — the coupling of frozen cube ⊗ $[[4,0,2]]$ gives Eq. (4), a $[[12,2,4]]$ code
-- statement:
--   Couple the frozen cube (qubits 1–8) to the $[[4,0,2]]$ kernel (qubits 9–12, a stabilizer state) by the eight CNOTs from kernel qubit 12 onto 1, 2, from 11 onto 3, 4, from 10 onto 5, 6 and from 9 onto 7, 8 (no twist). The stabilizer spaces of the coupled code are exactly those of the checks of Eq. (4). The frozen cube's logicals $\bar X_1,\bar X_2,\bar Z_1,\bar Z_2$ remain nontrivial logicals of the Carbon code, $\bar Z_1$ up to the kernel stabilizer $Z_9Z_{10}Z_{11}Z_{12}$ (the coupling carries $\bar Z_1$ to $\bar Z_1Z_9Z_{10}Z_{11}Z_{12}$). The seed has $(d_X,d_Z)=(4,2)$; the Carbon code is a valid CSS code with $k=2$ and $(d_X,d_Z)=(4,4)$.
--
--   Differences from the source:
--   - encoding: qubits labelled 1, …, n → index i : Fin n is qubit i + 1 (lab, labSet, qb); reason: Lean convention, no instance changes
--   - encoding: the coupled code Q = W(S ⊗ K) → coupledCode S K M N with Q_X = E(S_X ⊕ K_X), Q_Z = E^{-T}(S_Z ⊕ K_Z) (Appendix A 1), code space coupledSpace = W·codeSpace(S ⊗ K); reason: the binary form of Appendix A 1; Eqs. (11)-(13) (milestone eq_11_12) state that it is W(S ⊗ K)
--   - encoding: qubits 1..8 seed, 9..12 kernel → Fin 8 ⊕ Fin 4 identified with Fin 12 by finSumFinEquiv (kernel index j is qubit 9 + j); reason: the paper's numbering
-- source:
--   arXiv:2610.06730v1, Carbon code from the frozen cube (Section III, PDF 5), p. 5

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_b4.hex_b5.Def_DepthOneCSS_Carbon

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Carbon code from the frozen cube (Sec. III, p. 5). Conjugating the stabilizers of
frozen cube `⊗ [[4,0,2]]` by the eight coupling CNOTs gives exactly the checks of Eq. (4). The
frozen cube's logicals `X̄₁, X̄₂, Z̄₁, Z̄₂` remain logical operators of the coupled code (`Z̄₁` up to
the kernel stabilizer `Z9Z10Z11Z12`: the coupling carries `Z̄₁` to `Z̄₁ Z9Z10Z11Z12`). The kernel is
a stabilizer state; the X distance `4` of the seed is retained and the Z distance doubles from `2`
to `4`, so the Carbon code is `[[12,2,4]]`. -/
theorem carbon_coupled :
    (coupledCode frozenCube kernel402 carbonM 0).reindex finSumFinEquiv = carbon ∧
    kernel402.IsStabilizerState ∧
    (∀ j, toCarbon (frozenXbar j) ∈ carbon.LX) ∧ (∀ j, toCarbon (frozenZbar j) ∈ carbon.LZ) ∧
    (fun k => zImage carbonM (frozenZbar 0) (finSumFinEquiv.symm k)) =
      toCarbon (frozenZbar 0) + lab [9, 10, 11, 12] ∧
    frozenCube.dX = 4 ∧ frozenCube.dZ = 2 ∧ carbon.dX = 4 ∧ carbon.dZ = 4 ∧
    carbon.IsValid ∧ carbon.numLogical = 2 := by sorry

end DepthOneCSS
