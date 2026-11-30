-- Prove2me | Theorems.hex_c6.hex_ea.Thm_LateralTheory_E_QuasiFiniteAtDescent_LeafQFAtDescend_of
-- name    : LateralTheory.E.QuasiFiniteAtDescent.LeafQFAtDescend_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:13:29.889495+00:00
-- url     : https://prove2.me/theorems/c6eabc22-ff34-5fcc-864d-79fe9084e891
-- title:
--   Quasi Finite At Descent: Leaf QFAt Descend of
-- statement:
--   The Quasi Finite At Descent construction uses the Leaf QFAt Descend of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/QuasiFiniteAtOfIsOpenFiber.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/QuasiFiniteAtOfIsOpenFiber.lean#L35-L42

import Definitions.hex_51.hex_38.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadLQFMapVtuPfG
import Definitions.hex_09.hex_40.Def_Development_EtaleCohomology_EtaleSheaves_QuasiFiniteAtOfIsOpenFiber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.QuasiFiniteAtDescent

theorem LateralTheory.E.QuasiFiniteAtDescent.LeafQFAtDescend_of : LateralTheory.E.SpreadingOutLocallyQuasiFinite.LeafQFAtDescend := by sorry
