-- Prove2me | Theorems.hex_b8.hex_48.Thm_GlobalTheory_RowLev_FixedChoice_isChoice_wB_plGw
-- name    : GlobalTheory.RowLev.FixedChoice.isChoice_wB_plGw
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:25:00.257484+00:00
-- url     : https://prove2.me/theorems/b84828a1-a967-5cae-94d3-80e07d7db353
-- title:
--   Fixed Choice: is Choice w B pl Gw
-- statement:
--   The Fixed Choice construction uses the is Choice w B pl Gw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedTypePrimePlacesChoiceOnePerConjugatePair.lean#L14-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedTypePrimePlacesChoiceOnePerConjugatePair.lean#L14-L58

import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_c7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsChoiceAndIsChoiceOfCard
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_ef.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsReductionActionChosenPlaces
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_a1.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedTypePrimePlacesChoiceOnePerConjugatePair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.principalLevelFrame Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField ReciprocityTheory.Aut Formalism.AUTREP GlobalTheory.Mem.SRe GlobalTheory.LabPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM
open Formalism.MainNotions.BridgeLemma IsDedekindDomain
open GlobalTheory GlobalTheory.RowLev GlobalTheory.RowLev.FixedChoice

theorem GlobalTheory.RowLev.FixedChoice.isChoice_wB_plGw : ∀ (D : D7) (X : HidaSetting D), GlobalTheory.RowLev.IsChoice X.B.I D.host.g D.nd.PlG (fun k v => Formalism.L2.SG.Pf.RowDictPf.wB X (D.naut.plGw k v)) := by sorry
