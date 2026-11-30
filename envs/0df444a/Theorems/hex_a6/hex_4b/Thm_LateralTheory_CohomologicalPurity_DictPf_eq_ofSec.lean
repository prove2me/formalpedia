-- Prove2me | Theorems.hex_a6.hex_4b.Thm_LateralTheory_CohomologicalPurity_DictPf_eq_ofSec
-- name    : LateralTheory.CohomologicalPurity.DictPf.eq_ofSec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:49:53.347367+00:00
-- url     : https://prove2.me/theorems/a64b7bc5-6297-5bd8-87c0-3d9e64912af1
-- title:
--   Dict Pf: eq of Sec
-- statement:
--   The Dict Pf construction uses the eq of Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEvPf.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEvPf.lean#L20-L34

import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
import Definitions.hex_fb.hex_52.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEvPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.KummerTheory.FlasquePf
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf
variable {R : Type} [CommRing R] {G : Shv R} {X : Scheme.{0}}

theorem LateralTheory.CohomologicalPurity.DictPf.eq_ofSec (m : (free R).obj (yoneda.obj X) ⟶ G) : m = ofSec G (ev m) := by sorry
