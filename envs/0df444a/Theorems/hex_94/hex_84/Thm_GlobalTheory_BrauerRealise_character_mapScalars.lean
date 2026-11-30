-- Prove2me | Theorems.hex_94.hex_84.Thm_GlobalTheory_BrauerRealise_character_mapScalars
-- name    : GlobalTheory.BrauerRealise.character_mapScalars
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:09:31.058353+00:00
-- url     : https://prove2.me/theorems/94849277-fef4-4e80-8432-a69173c28dd6
-- title:
--   Brauer Realise: character map Scalars
-- statement:
--   The Brauer Realise construction uses the character map Scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbsIrrCharRealiseOfPrimitiveRootCard.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbsIrrCharRealiseOfPrimitiveRootCard.lean#L96-L99

import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_83.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharOfIsPrimitiveRoot
import Definitions.hex_6a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrCharRealiseOfPrimitiveRootCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.BrauerRealise
variable {G : Type} [Group G] [Fintype G]

theorem GlobalTheory.BrauerRealise.character_mapScalars {K k : Type} [Field K] [Field k] (f : K →+* k) {n : ℕ}
    (ρ : Representation K G (Fin n → K)) (g : G) : (mapScalars f ρ).character g = f (ρ.character g) := by sorry
