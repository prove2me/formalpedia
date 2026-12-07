-- Prove2me | Theorems.hex_87.hex_7f.Thm_GlobalTheory_TateUnr_absE_locIdele_eq_zpow
-- name    : GlobalTheory.TateUnr.absE_locIdele_eq_zpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:20:57.468612+00:00
-- url     : https://prove2.me/theorems/877f5a71-3c6e-5709-816c-ee8778746829
-- title:
--   Tate Unr: abs E loc Idele eq zpow
-- statement:
--   The Tate Unr construction uses the abs E loc Idele eq zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdelesAbsNormProduct.lean#L188-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdelesAbsNormProduct.lean#L188-L215

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_3e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedCompW
import Definitions.hex_c7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbs
import Definitions.hex_36.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesAbsNormProduct
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_PlaceAbove_absE_locIdele_of_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open GlobalTheory.TateUnr
noncomputable section
open GlobalTheory GlobalTheory.TateUnr
open GlobalTheory.PlaceAbove (absE_locIdele_of_unit)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.TateUnr.absE_locIdele_eq_zpow (w : HeightOneSpectrum (𝓞 E)) (α x : (w.adicCompletion E)ˣ)
    (hα : Valued.v (α : w.adicCompletion E) = WithZero.exp (-1)) :
    absE F E (locIdele F w x) =
      absE F E (locIdele F w α) ^ (-WithZero.log (Valued.v (x : w.adicCompletion E))) := by sorry
