-- Prove2me | Theorems.hex_95.hex_98.Thm_LateralTheory_E_LeafEvMkPf_preLift_app
-- name    : LateralTheory.E.LeafEvMkPf.preLift_app
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:52.451363+00:00
-- url     : https://prove2.me/theorems/95982361-a04f-5544-8f36-e6360b6ea2fa
-- title:
--   Leaf Ev Mk Pf: pre Lift app
-- statement:
--   The Leaf Ev Mk Pf construction uses the pre Lift app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafEvMkPf.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafEvMkPf.lean#L29-L32

import Definitions.hex_ed.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassExistence
import Definitions.hex_db.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_LeafEvMkPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafEvMkPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafEvMkPf.preLift_app {P : PSh} {F : Shv R} (a : ∀ U : Scheme.{0}, P.obj (op U) → Sec F U) (ha) (U : Scheme.{0})
    (x : P.obj (op U)) : ((preLift a ha).app (op U)).hom (ModuleCat.freeMk (ULift.up x)) = a U x := by sorry
