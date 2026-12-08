-- Prove2me | Theorems.hex_60.hex_de.Thm_GlobalTheory_ContrModR_symplOH_zero_r
-- name    : GlobalTheory.ContrModR.symplOH_zero_r
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T00:49:12.262367+00:00
-- url     : https://prove2.me/theorems/60de3da4-5772-5def-92fc-4412f5b5a9a5
-- title:
--   Contr Mod R: sympl OH zero r
-- statement:
--   The Contr Mod R construction uses the sympl OH zero r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaContractionIsLocalModelSecondVariable.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaContractionIsLocalModelSecondVariable.lean#L102-L104

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_7d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousKappa
import Definitions.hex_b5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunSuperpositionTargetOrthSummand
import Definitions.hex_cb.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaContractionIsLocalModelSecondVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped Topology
open GlobalTheory GlobalTheory.ContrModR
variable {D : D7} (ψ : AddChar (AF D.host.F) ℂ)

theorem GlobalTheory.ContrModR.symplOH_zero_r {S T : HSp D} (x : WO S T) : symplOH S T x 0 = 0 := by sorry
