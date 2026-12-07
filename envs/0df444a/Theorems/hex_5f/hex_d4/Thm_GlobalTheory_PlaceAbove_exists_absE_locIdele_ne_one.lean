-- Prove2me | Theorems.hex_5f.hex_d4.Thm_GlobalTheory_PlaceAbove_exists_absE_locIdele_ne_one
-- name    : GlobalTheory.PlaceAbove.exists_absE_locIdele_ne_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:13:51.954881+00:00
-- url     : https://prove2.me/theorems/5fd4fcc5-7ca7-57c0-a763-008357eb44e8
-- title:
--   Place Above: exists abs E loc Idele ne one
-- statement:
--   The Place Above construction uses the exists abs E loc Idele ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlacesAboveAndNontrivialAbs.lean#L95-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlacesAboveAndNontrivialAbs.lean#L95-L134

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_c7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PlaceAbove
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.PlaceAbove.exists_absE_locIdele_ne_one (w : HeightOneSpectrum (𝓞 E)) :
    ∃ x : (w.adicCompletion E)ˣ, absE F E (locIdele F w x) ≠ 1 := by sorry
