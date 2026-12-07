-- Prove2me | Theorems.hex_5a.hex_36.Thm_P2M_GlobalTheory_CompanionTheory_NewformLiftConductor_ord_one__4ccaa6f3df49
-- name    : P2M_GlobalTheory_CompanionTheory_NewformLiftConductor_ord_one__4ccaa6f3df49
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:41.835487+00:00
-- url     : https://prove2.me/theorems/5a36fada-0b6a-5421-8c14-a771850a03ce
-- title:
--   P2 M Global Theory Companion Theory Newform Lift Conductor ord one  4ccaa6f3df49: P2 M Global Theory Companion Theory Newform Lift Conductor ord one  4ccaa6f3df49
-- statement:
--   The P2 M Global Theory Companion Theory Newform Lift Conductor ord one  4ccaa6f3df49 construction uses the P2 M Global Theory Companion Theory Newform Lift Conductor ord one  4ccaa6f3df49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftConductor.lean#L64-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftConductor.lean#L64-L64

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ba.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftConductor
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_0a.hex_c8.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle_of_ne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftConductor
open Ad3 Ad3.R
open IdeleGroup (finiteUnitsSingle finiteComponent ofFinite prodEquiv diagonal finiteComponent_finiteUnitsSingle finiteComponent_finiteUnitsSingle_of_ne ofFinite_finiteUnitsSingle)

theorem P2M_GlobalTheory_CompanionTheory_NewformLiftConductor_ord_one__4ccaa6f3df49 (v : Pl) : ord (1 : Qv v) = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«NewformLiftConductor».«ord_one'» := P2M_GlobalTheory_CompanionTheory_NewformLiftConductor_ord_one__4ccaa6f3df49
