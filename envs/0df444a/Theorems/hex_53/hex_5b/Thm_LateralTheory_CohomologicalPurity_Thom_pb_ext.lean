-- Prove2me | Theorems.hex_53.hex_5b.Thm_LateralTheory_CohomologicalPurity_Thom_pb_ext
-- name    : LateralTheory.CohomologicalPurity.Thom.pb_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:54:15.367403+00:00
-- url     : https://prove2.me/theorems/535b2246-9c07-581d-9c59-544fb198e10a
-- title:
--   Thom: pb ext
-- statement:
--   The Thom construction uses the pb ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPBMapPf.lean#L11-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPBMapPf.lean#L11-L27

import Definitions.hex_4b.hex_c5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBPf
import Definitions.hex_47.hex_77.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBMapPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.pb_ext {X Y Z : Spc} (f : X ⟶ Z) (g : Y ⟶ Z) {n : ℕ} {U : Scheme.{0}} (x y : Sx (pullback f g) n U)
    (h1 : ((pullback.fst f g).app _).app _ x = ((pullback.fst f g).app _).app _ y)
    (h2 : ((pullback.snd f g).app _).app _ x = ((pullback.snd f g).app _).app _ y) : x = y := by sorry
