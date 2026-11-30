-- Prove2me | Theorems.hex_5f.hex_c1.Thm_LateralTheory_KummerTheory_ExactPf_inj
-- name    : LateralTheory.KummerTheory.ExactPf.inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:26:29.262725+00:00
-- url     : https://prove2.me/theorems/5fc116d3-ad71-4760-89d5-550f31e166aa
-- title:
--   Exact Pf: inj
-- statement:
--   The Exact Pf construction uses the inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ExactPf.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ExactPf.lean#L45-L46

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_31.hex_e6.Def_Development_EtaleCohomology_KummerTheory_ExactPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ExactPf
open LateralTheory.KummerTheory LateralTheory.KummerTheory.ContCut
variable {R : Type} [CommRing R]

theorem LateralTheory.KummerTheory.ExactPf.inj (F : Shv R) (m : ℤ) : Injective ((res R F).X m) := by sorry
