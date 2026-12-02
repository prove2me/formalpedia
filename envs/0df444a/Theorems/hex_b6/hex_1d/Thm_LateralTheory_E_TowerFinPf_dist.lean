-- Prove2me | Theorems.hex_b6.hex_1d.Thm_LateralTheory_E_TowerFinPf_dist
-- name    : LateralTheory.E.TowerFinPf.dist
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:56:03.859065+00:00
-- url     : https://prove2.me/theorems/b61d9015-30ae-5059-86f0-872676a58251
-- title:
--   Tower Fin Pf: dist
-- statement:
--   The Tower Fin Pf construction uses the dist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TowerFinPf.lean#L122-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TowerFinPf.lean#L122-L124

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
variable {R : Type} [CommRing R]

theorem LateralTheory.E.TowerFinPf.dist (K : Cx R) (a : ℤ) (hK : ∀ i, i < a → IsZero (K.X i)) :
    CochainComplex.trianglehOfDegreewiseSplit (MainNotions K a hK) (spl K a hK) ∈ distTriang _ := by sorry
