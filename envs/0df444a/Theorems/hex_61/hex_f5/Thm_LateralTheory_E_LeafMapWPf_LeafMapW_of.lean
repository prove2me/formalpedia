-- Prove2me | Theorems.hex_61.hex_f5.Thm_LateralTheory_E_LeafMapWPf_LeafMapW_of
-- name    : LateralTheory.E.LeafMapWPf.LeafMapW_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:13:58.206027+00:00
-- url     : https://prove2.me/theorems/61f5ae37-dec1-5c9b-a7aa-a5967fee3e05
-- title:
--   Leaf Map WPf: Leaf Map W of
-- statement:
--   The Leaf Map WPf construction uses the Leaf Map W of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafMapWPf.lean#L95-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafMapWPf.lean#L95-L95

import Definitions.hex_a9.hex_d3.Def_Development_EtaleCohomology_EtaleSheaves_HalfDegreeVanishing
import Definitions.hex_10.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_LeafMapWPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf LateralTheory.E.HalfDegreeVanishing
open LateralTheory LateralTheory.E LateralTheory.E.LeafMapWPf
variable {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b))

theorem LateralTheory.E.LeafMapWPf.LeafMapW_of : LateralTheory.E.HalfDegreeVanishing.LeafMapW := by sorry
