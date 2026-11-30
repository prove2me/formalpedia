-- Prove2me | Theorems.hex_c1.hex_55.Thm_LateralTheory_KummerTheory_FlasquePf_Flasque_of
-- name    : LateralTheory.KummerTheory.FlasquePf.Flasque_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:26:13.731411+00:00
-- url     : https://prove2.me/theorems/c15521e2-58a6-5e55-a3cf-f729d00fb575
-- title:
--   Flasque Pf: Flasque of
-- statement:
--   The Flasque Pf construction uses the Flasque of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FlasquePf.lean#L80-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FlasquePf.lean#L80-L95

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

theorem LateralTheory.KummerTheory.FlasquePf.Flasque_of : LateralTheory.KummerTheory.ContCut.Flasque := by sorry
