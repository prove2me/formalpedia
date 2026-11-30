-- Prove2me | Theorems.hex_cd.hex_c3.Thm_LateralTheory_KummerTheory_TwSec_of
-- name    : LateralTheory.KummerTheory.TwSec_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:28:07.723806+00:00
-- url     : https://prove2.me/theorems/cdc3175a-2695-5e1c-982b-c68e4a0a029d
-- title:
--   Kummer Theory: Tw Sec of
-- statement:
--   The Kummer Theory construction uses the Tw Sec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwSecPf.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwSecPf.lean#L16-L31

import Definitions.hex_48.hex_de.Def_Development_EtaleCohomology_KummerTheory_TwSecPfGamma
import Definitions.hex_b5.hex_78.Def_Development_EtaleCohomology_KummerTheory_TwSecPf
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
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.TwSec_of (h1 : PrimTors) (h2 : SecSH) : TwSec := by sorry
