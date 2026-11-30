-- Prove2me | Theorems.hex_82.hex_5b.Thm_LateralTheory_EtaleFoundations_AwPf_simplex_subinterval_back_comp_face_above_front
-- name    : LateralTheory.EtaleFoundations.AwPf.simplex_subinterval_back_comp_face_above_front
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:26.680119+00:00
-- url     : https://prove2.me/theorems/825b0c90-aef8-58b8-92c3-b22893efa6dc
-- title:
--   Aw Pf: simplex subinterval back comp face above front
-- statement:
--   The Aw Pf construction uses the simplex subinterval back comp face above front property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAwPf.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAwPf.lean#L61-L69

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

theorem LateralTheory.EtaleFoundations.AwPf.simplex_subinterval_back_comp_face_above_front (p r : ℕ) (k : Fin (p + r + 2)) (hk : p < (k : ℕ)) (h1 : p + r ≤ p + r)
    (h2 : p + (r + 1) ≤ p + r + 1) :
    sb p r h1 ≫ SimplexCategory.δ k = SimplexCategory.δ (⟨k - p, by omega⟩ : Fin (r + 2)) ≫ sb p (r + 1) h2 := by sorry
