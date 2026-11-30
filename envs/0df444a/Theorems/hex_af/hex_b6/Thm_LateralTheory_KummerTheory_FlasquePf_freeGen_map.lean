-- Prove2me | Theorems.hex_af.hex_b6.Thm_LateralTheory_KummerTheory_FlasquePf_freeGen_map
-- name    : LateralTheory.KummerTheory.FlasquePf.freeGen_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:26:11.977477+00:00
-- url     : https://prove2.me/theorems/afb69115-45da-56c5-af66-29419fefd1de
-- title:
--   Flasque Pf: free Gen map
-- statement:
--   The Flasque Pf construction uses the free Gen map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FlasquePf.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FlasquePf.lean#L37-L48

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

theorem LateralTheory.KummerTheory.FlasquePf.freeGen_map {P Q : PSh} (m : P ⟶ Q) {V : Scheme.{0}} (x : P.obj (op V)) :
    (((free R).map m).hom.app (op V)).hom (freeGen R P V x) = freeGen R Q V (m.app _ x) := by sorry
