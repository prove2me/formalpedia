-- Prove2me | Theorems.hex_d2.hex_77.Thm_P2M_GlobalTheory_PlaceAbove_exists_under_eq__3c866df85f76
-- name    : P2M_GlobalTheory_PlaceAbove_exists_under_eq__3c866df85f76
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:18:41.317503+00:00
-- url     : https://prove2.me/theorems/d277c840-f906-58d7-85dd-37430f7fe349
-- title:
--   P2 M Global Theory Place Above exists under eq  3c866df85f76: P2 M Global Theory Place Above exists under eq  3c866df85f76
-- statement:
--   The P2 M Global Theory Place Above exists under eq  3c866df85f76 construction uses the P2 M Global Theory Place Above exists under eq  3c866df85f76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlacesAboveAndNontrivialAbs.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlacesAboveAndNontrivialAbs.lean#L51-L54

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

theorem P2M_GlobalTheory_PlaceAbove_exists_under_eq__3c866df85f76 (v : HeightOneSpectrum (𝓞 F)) : ∃ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v := by sorry

alias «GlobalTheory».«PlaceAbove».«exists_under_eq'» := P2M_GlobalTheory_PlaceAbove_exists_under_eq__3c866df85f76
