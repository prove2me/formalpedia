-- Prove2me | Theorems.hex_b5.hex_89.Thm_LateralTheory_KummerTheory_TwSESPf_tz_kill
-- name    : LateralTheory.KummerTheory.TwSESPf.tz_kill
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:33:20.742681+00:00
-- url     : https://prove2.me/theorems/b589315c-bbab-57a5-a1dd-caf5fccab063
-- title:
--   Tw SESPf: tz kill
-- statement:
--   The Tw SESPf construction uses the tz kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwSESPf.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwSESPf.lean#L38-L42

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_7c.hex_6f.Def_Development_EtaleCohomology_KummerTheory_TwSESPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.TwSESPf
open LateralTheory.KummerTheory.BockCut

theorem LateralTheory.KummerTheory.TwSESPf.tz_kill (q : ℕ) (i : ℤ) {U : Scheme.{0}} (y : Sec (TZ q i) U) : q • y = 0 := by sorry
