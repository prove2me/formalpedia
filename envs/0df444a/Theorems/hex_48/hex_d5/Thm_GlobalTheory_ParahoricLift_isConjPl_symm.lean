-- Prove2me | Theorems.hex_48.hex_d5.Thm_GlobalTheory_ParahoricLift_isConjPl_symm
-- name    : GlobalTheory.ParahoricLift.isConjPl_symm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T07:55:09.817661+00:00
-- url     : https://prove2.me/theorems/48d5bda6-da70-5202-b9f8-eeb34d630689
-- title:
--   Parahoric Lift: is Conj Pl symm
-- statement:
--   The Parahoric Lift construction uses the is Conj Pl symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParahoricLevelLiftsExist.lean#L349-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParahoricLevelLiftsExist.lean#L349-L353

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_a5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicUnitarySplitPlaceComponent
import Definitions.hex_bd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialOfSplitPlaceStabilizer
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ParahoricLift
open GlobalTheory.LevSplit Formalism.L2.NTheta
variable {D : D7}

theorem GlobalTheory.ParahoricLift.isConjPl_symm {P P' : Pl D.host.E} (h : Lev.IsConjPl P P') : Lev.IsConjPl P' P := by sorry
