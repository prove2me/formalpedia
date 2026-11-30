-- Prove2me | Theorems.hex_c9.hex_20.Thm_SYK_CLT_Setting_disorderMatrix_apply
-- name    : SYK.CLT.Setting.disorderMatrix_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:36.78529+00:00
-- url     : https://prove2.me/theorems/c92002ce-df8c-5c30-aa19-1e47214e0052
-- title:
--   Setting: disorder Matrix apply
-- statement:
--   The continuous linear Hamiltonian map evaluates to the normalized Hamiltonian.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L34-L36
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L34-L36

module
public import Definitions.hex_e0.hex_30.Def_SYK_Analysis_Matrix_TraceExpDerivatives
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.disorderMatrix_apply {q : ℕ} (S : Setting q) (n : ℕ)
    (g : CouplingSpace (S.N n) q) :
    S.disorderMatrix n g = normalizedHamiltonian (S.params n) (S.majorana n) g := by sorry
