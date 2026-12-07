-- Prove2me | Theorems.hex_a3.hex_15.Thm_P2M_GlobalTheory_CompanionTheory_UnfoldingAlt_LiftTV_U__tr_cb674b007cdc
-- name    : P2M_GlobalTheory_CompanionTheory_UnfoldingAlt_LiftTV_U__tr_cb674b007cdc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:41:17.034193+00:00
-- url     : https://prove2.me/theorems/a31565ac-4790-539b-9d43-7665686b619f
-- title:
--   P2 M Global Theory Companion Theory Unfolding Alt Lift TV U  tr cb674b007cdc: P2 M Global Theory Companion Theory Unfolding Alt Lift TV U  tr cb674b007cdc
-- statement:
--   The P2 M Global Theory Companion Theory Unfolding Alt Lift TV U  tr cb674b007cdc construction uses the P2 M Global Theory Companion Theory Unfolding Alt Lift TV U  tr cb674b007cdc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransposeInverseLiftArchimedeanSmooth.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransposeInverseLiftArchimedeanSmooth.lean#L52-L54

import Mathlib
import Definitions.hex_21.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSpaceTransposeInverseStatement
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchSmoothCompTransposeInvStatement
import Definitions.hex_b5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionCompTransposeInvStatement
import Definitions.hex_d2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModerateGrowthCompTransposeInvStatement
import Definitions.hex_22.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalCompTransposeInvStatement
import Definitions.hex_94.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCompTransposeInvStatement
import Definitions.hex_e2.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformPropertiesStatement
import Definitions.hex_78.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInvPropertiesStatement
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_ca.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInverseLiftArchimedeanSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.LiftTV

theorem P2M_GlobalTheory_CompanionTheory_UnfoldingAlt_LiftTV_U__tr_cb674b007cdc {V : Submodule ℂ (G3 → ℂ)} (U : V →ₗ[ℂ] archSmooth ℚ 3) (W : V) (h : tr W.1 ∈ tV V) :
    U' U ⟨tr W.1, h⟩ = S (U W) := by sorry

alias «GlobalTheory».«CompanionTheory».«UnfoldingAlt».«LiftTV».«U'_tr» := P2M_GlobalTheory_CompanionTheory_UnfoldingAlt_LiftTV_U__tr_cb674b007cdc
