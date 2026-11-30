-- Prove2me | Theorems.hex_b3.hex_28.Thm_GlobalTheory_PlaceProj_card_hom_le
-- name    : GlobalTheory.PlaceProj.card_hom_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:15:58.418201+00:00
-- url     : https://prove2.me/theorems/b328ff54-1e94-57e9-82e0-5583836ae0e8
-- title:
--   Place Proj: card hom le
-- statement:
--   The Place Proj construction uses the card hom le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L209-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L209-L246

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj

theorem GlobalTheory.PlaceProj.card_hom_le {M k ι : Type} [CommRing M] [CommRing k] [IsDomain k] [Finite ι] (l d : ℕ) (hl : l.Prime)
    (hd : d ≠ 0) [CharP k l] (j : M →+* k) (hj : Function.Injective j) (hq : ∀ x, j x ^ l ^ d = j x)
    (f : ι → M →+* k) (hf : Function.Injective f) : Nat.card ι ≤ d := by sorry
