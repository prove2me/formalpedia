-- Prove2me | Theorems.hex_86.hex_46.Thm_LateralTheory_EWeil_AdicFinPf_lev_red
-- name    : LateralTheory.EWeil.AdicFinPf.lev_red
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:32:28.939047+00:00
-- url     : https://prove2.me/theorems/864680a8-6c43-5e61-b700-dc6cc165396c
-- title:
--   Adic Fin Pf: lev red
-- statement:
--   The Adic Fin Pf construction uses the lev red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicFinPf.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicFinPf.lean#L20-L21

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

theorem LateralTheory.EWeil.AdicFinPf.lev_red (k : ℕ) (x : Hl l E n i) :
    red (l ^ (k + 1)) (l ^ k) E n i (LateralTheory.KummerTheory.lev l x (k + 1)) = LateralTheory.KummerTheory.lev l x k := by sorry
