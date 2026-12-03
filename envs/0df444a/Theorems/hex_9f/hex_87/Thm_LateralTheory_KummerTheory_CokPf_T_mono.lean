-- Prove2me | Theorems.hex_9f.hex_87.Thm_LateralTheory_KummerTheory_CokPf_T_mono
-- name    : LateralTheory.KummerTheory.CokPf.T_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T01:14:22.808814+00:00
-- url     : https://prove2.me/theorems/9f876e45-a18d-501d-ad0e-c16f56e50fa1
-- title:
--   Cok Pf: T mono
-- statement:
--   The Cok Pf construction uses the T mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AdicLimPfCok.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AdicLimPfCok.lean#L13-L17

import Definitions.hex_0b.hex_7f.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfKer
import Definitions.hex_61.hex_83.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfCok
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.CokPf
variable (l : ℕ) [Fact l.Prime]

theorem LateralTheory.KummerTheory.CokPf.T_mono (E : Spc) (n i : ℤ) : Monotone (T l E n i) := by sorry
