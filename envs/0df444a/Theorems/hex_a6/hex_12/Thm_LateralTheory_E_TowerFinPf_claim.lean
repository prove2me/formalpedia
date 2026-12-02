-- Prove2me | Theorems.hex_a6.hex_12.Thm_LateralTheory_E_TowerFinPf_claim
-- name    : LateralTheory.E.TowerFinPf.claim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:56:03.863809+00:00
-- url     : https://prove2.me/theorems/a6120e36-dd84-5dc6-8e47-e340285dcba4
-- title:
--   Tower Fin Pf: claim
-- statement:
--   The Tower Fin Pf construction uses the claim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TowerFinPf.lean#L175-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TowerFinPf.lean#L175-L197

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_7b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_TowerFinPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Category Pretriangulated GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
open LateralTheory LateralTheory.E LateralTheory.E.TowerFinPf
variable (R : Type) [CommRing R] (F : Shv R) (n : ℤ)

theorem LateralTheory.E.TowerFinPf.claim : ∀ (N : ℕ) {K L : Cx R} (f : K ⟶ L),
    (∀ i : ℤ, (0 < i ∨ i < -(N : ℤ) + 1) → IsZero (K.X i) ∧ IsZero (L.X i)) →
    (∀ p : ℕ, RelK R F n (pieceC R f p)) → RelK R F n f
  := by sorry
