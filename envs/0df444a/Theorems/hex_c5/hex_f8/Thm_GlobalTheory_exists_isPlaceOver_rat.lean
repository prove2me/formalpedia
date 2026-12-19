-- Prove2me | Theorems.hex_c5.hex_f8.Thm_GlobalTheory_exists_isPlaceOver_rat
-- name    : GlobalTheory.exists_isPlaceOver_rat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T15:06:28.807494+00:00
-- url     : https://prove2.me/theorems/c5f833ca-5526-5ace-92b1-8b758ba378d1
-- title:
--   Global Theory: exists is Place Over rat
-- statement:
--   The Global Theory construction uses the exists is Place Over rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsPlaceOverRat.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsPlaceOverRat.lean#L8-L12

import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_30.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsPlaceOverRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
open GlobalTheory

theorem GlobalTheory.exists_isPlaceOver_rat :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (q : Pl),
      ∃ B : ValuationSubring Ω, IsPlaceOver B q := by sorry
