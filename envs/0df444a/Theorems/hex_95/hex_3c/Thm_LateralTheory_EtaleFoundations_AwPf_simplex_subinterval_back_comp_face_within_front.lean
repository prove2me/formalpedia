-- Prove2me | Theorems.hex_95.hex_3c.Thm_LateralTheory_EtaleFoundations_AwPf_simplex_subinterval_back_comp_face_within_front
-- name    : LateralTheory.EtaleFoundations.AwPf.simplex_subinterval_back_comp_face_within_front
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:14.134258+00:00
-- url     : https://prove2.me/theorems/953c488b-c67f-5c7a-a321-87e3d180e321
-- title:
--   Aw Pf: simplex subinterval back comp face within front
-- statement:
--   The Aw Pf construction uses the simplex subinterval back comp face within front property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAwPf.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAwPf.lean#L41-L49

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_56.hex_f6.Def_Development_EtaleCohomology_TateTwists_LeafAwPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AwPf

theorem LateralTheory.EtaleFoundations.AwPf.simplex_subinterval_back_comp_face_within_front (p r : ℕ) (k : Fin (p + r + 2)) (hk : (k : ℕ) ≤ p) (h1 : p + r ≤ p + r)
    (h2 : (p + 1) + r ≤ p + r + 1) :
    sb p r h1 ≫ SimplexCategory.δ k = sb (p + 1) r h2 := by sorry
