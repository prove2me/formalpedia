-- Prove2me | Theorems.hex_6f.hex_9e.Thm_LateralTheory_E_QuasiFiniteAtDescent_qf_of_fiberMap
-- name    : LateralTheory.E.QuasiFiniteAtDescent.qf_of_fiberMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:13:26.418666+00:00
-- url     : https://prove2.me/theorems/6f9ed287-98eb-5681-ae82-2a531762c790
-- title:
--   Quasi Finite At Descent: qf of fiber Map
-- statement:
--   The Quasi Finite At Descent construction uses the qf of fiber Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/QuasiFiniteAtOfIsOpenFiber.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/QuasiFiniteAtOfIsOpenFiber.lean#L21-L33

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

theorem LateralTheory.E.QuasiFiniteAtDescent.qf_of_fiberMap {CA CB A B : Scheme.{0}} (γ : CA ⟶ CB) (g : A ⟶ B) (vA : CA ⟶ A) (vB : CB ⟶ B)
    [LocallyOfFiniteType g] [LocallyOfFiniteType γ] (x : CA)
    (φ : γ.fiber (γ x) ⟶ g.fiber (vB (γ x))) (hφ : UniversallyOpen φ)
    (e : φ ≫ g.fiberι (vB (γ x)) = γ.fiberι (γ x) ≫ vA) (hx : γ.QuasiFiniteAt x) :
    g.QuasiFiniteAt (vA x) := by sorry
