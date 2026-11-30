-- Prove2me | Theorems.hex_98.hex_87.Thm_LateralTheory_E_LeafConsPfB_L3
-- name    : LateralTheory.E.LeafConsPfB.L3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:30:05.223825+00:00
-- url     : https://prove2.me/theorems/9887c289-98bb-586d-a660-c017687629f3
-- title:
--   Leaf Cons Pf B: L3
-- statement:
--   The Leaf Cons Pf B construction uses the L3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConsPfB.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConsPfB.lean#L49-L52

import Definitions.hex_25.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPf
import Definitions.hex_62.hex_4a.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPfA
import Definitions.hex_57.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafConsPfB
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafConsPfA
set_option maxHeartbeats 800000

theorem LateralTheory.E.LeafConsPfB.L3 {B W Y : Scheme.{0}} (p : Y ⟶ B) (ι : W ⟶ B) :
    uT p ι ≫ pullback.snd p ι = toBW p ι (top B) ≫ pullback.snd (top B).hom ι := by sorry
