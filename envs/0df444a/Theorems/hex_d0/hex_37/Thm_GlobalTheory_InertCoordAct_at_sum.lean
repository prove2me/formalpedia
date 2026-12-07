-- Prove2me | Theorems.hex_d0.hex_37.Thm_GlobalTheory_InertCoordAct_at_sum
-- name    : GlobalTheory.InertCoordAct.at_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:12:14.507415+00:00
-- url     : https://prove2.me/theorems/d03799d1-4531-5a3e-9485-5b4cd81d553d
-- title:
--   Inert Coord Act: at sum
-- statement:
--   The Inert Coord Act construction uses the at sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceActionOnTensorCoords.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceActionOnTensorCoords.lean#L16-L19

import Mathlib
import Definitions.hex_81.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InclRMulPtAt
import Definitions.hex_a8.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceActionOnTensorCoords
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9c.hex_5d.Thm_GlobalTheory_VacAny_at_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc GlobalTheory.InertCoord
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.InertCoordAct

theorem GlobalTheory.InertCoordAct.at_sum {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {v : Pl F}
    {ι : Type} (s : Finset ι) (f : ι → AE F E) (hf : ∀ i, At (evFin F v) (f i)) :
    At (evFin F v) (∑ i ∈ s, f i) := by sorry
