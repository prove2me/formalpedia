-- Prove2me | Theorems.hex_d6.hex_bd.Thm_PositivityTheory_ThKW_Eta_sing_mul
-- name    : PositivityTheory.ThKW.Eta.sing_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:54:27.232056+00:00
-- url     : https://prove2.me/theorems/d6bdedcc-3521-58db-9b82-924865c3e472
-- title:
--   Eta: sing mul
-- statement:
--   The Eta construction uses the sing mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/MemSEOfFin.lean#L221-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/MemSEOfFin.lean#L221-L225

import Mathlib
import Definitions.hex_17.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_EtaDef
import Definitions.hex_72.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHeckeCharacterExtendingBaseCharacte
import Definitions.hex_90.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCongruenceKernelIdeleCharacterTrivialAtInf
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensorCongruenceOfSupportedAtInfinity
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqNormCompletionTensorOfIsInertAt
import Definitions.hex_24.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldCompletionTensorOfIsInertAtStatement
import Definitions.hex_67.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInertStatement
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_20.hex_ad.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_MemSEOfFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF Formalism.IndefR.LiftF
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HeckeExtend GlobalTheory.HeckeExtend.AtInf GlobalTheory.SplitDetCharF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Eta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.ThKW.Eta.sing_mul (v : HeightOneSpectrum (𝓞 F)) (x y : Fv F v) : sing v x * sing v y = sing v (x * y) := by sorry
