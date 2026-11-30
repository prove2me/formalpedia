-- Prove2me | Theorems.hex_b0.hex_53.Thm_LateralTheory_E_QuasiFiniteAtDescent_quasiFiniteAt_of_isOpen_fiber
-- name    : LateralTheory.E.QuasiFiniteAtDescent.quasiFiniteAt_of_isOpen_fiber
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:13:26.249559+00:00
-- url     : https://prove2.me/theorems/b053fbd4-9281-5953-88bd-8a032f675a31
-- title:
--   Quasi Finite At Descent: quasi Finite At of is Open fiber
-- statement:
--   The Quasi Finite At Descent construction uses the quasi Finite At of is Open fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/QuasiFiniteAtOfIsOpenFiber.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/QuasiFiniteAtOfIsOpenFiber.lean#L8-L19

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

theorem LateralTheory.E.QuasiFiniteAtDescent.quasiFiniteAt_of_isOpen_fiber {X Y : Scheme.{0}} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (y : Y) (z : f.fiber y) (a : X) (hza : f.fiberι y z = a) (hz : IsOpen ({z} : Set (f.fiber y))) :
    f.QuasiFiniteAt a := by sorry
