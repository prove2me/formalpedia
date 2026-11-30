-- Prove2me | Theorems.hex_8b.hex_70.Thm_LateralTheory_EWeil_AdicFinPf_AdicFin_of
-- name    : LateralTheory.EWeil.AdicFinPf.AdicFin_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:32:17.004316+00:00
-- url     : https://prove2.me/theorems/8b70802d-aa35-5000-ba7c-cd45cd099756
-- title:
--   Adic Fin Pf: Adic Fin of
-- statement:
--   The Adic Fin Pf construction uses the Adic Fin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicFinPf.lean#L46-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicFinPf.lean#L46-L113

import Definitions.hex_6e.hex_02.Def_Development_EtaleCohomology_KummerTheory_AdicLimPf
import Definitions.hex_b2.hex_fe.Def_Development_EtaleCohomology_WeilConjectures_AdicFinPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.EtC
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AdicFinPf
variable (l : ℕ) [Fact l.Prime] (E : Spc) (n i : ℤ)

theorem LateralTheory.EWeil.AdicFinPf.AdicFin_of : LateralTheory.KummerTheory.AdicFin := by sorry
