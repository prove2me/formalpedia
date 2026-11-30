-- Prove2me | Theorems.hex_52.hex_6e.Thm_LateralTheory_EtaleFoundations_AcycPf_simplex_pair_first_face_cone_vertex_formula
-- name    : LateralTheory.EtaleFoundations.AcycPf.simplex_pair_first_face_cone_vertex_formula
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:29:54.5663+00:00
-- url     : https://prove2.me/theorems/526ef5f9-e36b-50ca-93e7-d387075de40d
-- title:
--   Acyc Pf: simplex pair first face cone vertex formula
-- statement:
--   The Acyc Pf construction uses the simplex pair first face cone vertex formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L86-L90

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_40.hex_4f.Def_Development_EtaleCohomology_TateTwists_LeafAcycPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AcycPf

theorem LateralTheory.EtaleFoundations.AcycPf.simplex_pair_first_face_cone_vertex_formula {N r : ℕ} (a : SimplexCategory.mk 0 ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk r ⟶ SimplexCategory.mk N) :
    Pr.d₁ (⟨1, r, cone a, b⟩ : Pr N) = X 0 r a b - X 0 r v0 b := by sorry
