-- Prove2me | Theorems.hex_85.hex_7f.Thm_LateralTheory_KummerTheory_AdicDeg_of
-- name    : LateralTheory.KummerTheory.AdicDeg_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:22:37.535968+00:00
-- url     : https://prove2.me/theorems/857fa381-967c-51c1-a338-d65dd60c6236
-- title:
--   Kummer Theory: Adic Deg of
-- statement:
--   The Kummer Theory construction uses the Adic Deg of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AdicDegPf.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AdicDegPf.lean#L20-L23

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_8d.hex_fc.Def_Development_EtaleCohomology_KummerTheory_AdicDegPf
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
open scoped TensorProduct
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.AdicDeg_of (h1 : AdicLim) (h2 : AdicAlg) : AdicDeg := by sorry
