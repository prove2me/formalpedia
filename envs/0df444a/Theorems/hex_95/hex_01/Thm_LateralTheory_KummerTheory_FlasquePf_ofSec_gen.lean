-- Prove2me | Theorems.hex_95.hex_01.Thm_LateralTheory_KummerTheory_FlasquePf_ofSec_gen
-- name    : LateralTheory.KummerTheory.FlasquePf.ofSec_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:26:12.023451+00:00
-- url     : https://prove2.me/theorems/9501acbe-973e-51e9-b382-beb23d5c0f01
-- title:
--   Flasque Pf: of Sec gen
-- statement:
--   The Flasque Pf construction uses the of Sec gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FlasquePf.lean#L50-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FlasquePf.lean#L50-L63

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.FlasquePf
variable {R : Type} [CommRing R]

theorem LateralTheory.KummerTheory.FlasquePf.ofSec_gen (G : Shv R) {W : Scheme.{0}} (t : Sec G W) :
    ((ofSec G t).hom.app (op W)).hom (freeGen R (yoneda.obj W) W (𝟙 W)) = t := by sorry
