-- Prove2me | Theorems.hex_b8.hex_b6.Thm_LateralTheory_KummerTheory_evLin
-- name    : LateralTheory.KummerTheory.evLin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:28:06.96252+00:00
-- url     : https://prove2.me/theorems/b8b6fb40-af12-5dfc-943c-7fdd63d403aa
-- title:
--   Kummer Theory: ev Lin
-- statement:
--   The Kummer Theory construction uses the ev Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictPfEv.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictPfEv.lean#L73-L76

import Definitions.hex_1b.hex_f6.Def_Development_EtaleCohomology_KummerTheory_DictPf
import Definitions.hex_e7.hex_47.Def_Development_EtaleCohomology_KummerTheory_DictPfEv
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
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.evLin : EvLin := by sorry
