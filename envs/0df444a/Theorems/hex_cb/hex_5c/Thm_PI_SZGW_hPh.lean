-- Prove2me | Theorems.hex_cb.hex_5c.Thm_PI_SZGW_hPh
-- name    : PI.SZGW.hPh
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:26:09.986917+00:00
-- url     : https://prove2.me/theorems/cb5c1b62-da4e-546c-acb7-0ad82b24253f
-- title:
--   SZGW: h Ph
-- statement:
--   The SZGW construction uses the h Ph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SplitZeroClosedness/SplitZeroGBd.lean#L225-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SplitZeroClosedness/SplitZeroGBd.lean#L225-L275

import Definitions.hex_4b.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_ZcFacts
import Definitions.hex_23.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_SplitZeroGBd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.SZGW
open PI.BeDiagZp PI.BeDiagZp.Asm PI.BeDiagZp.ContPf
variable {p : ℕ} [Fact p.Prime] {l ex ph : PowerSeries ℂ_[p]}
  (hex : PowerSeries.constantCoeff ex = 0) (hlex : PowerSeries.subst ex l = PowerSeries.X)
include hex hlex

theorem PI.SZGW.hPh (hZS : ZpSimeq) (hZI : ZpInt) (hZC : ZcFacts) (hp2 : p ≠ 2)
    (hgrp : IntegralMv (add l ex (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]))
    (hB : Simeq (be l ex ph (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) 0)
    (hphi : Simeq (phAt ph (mulBy l ex (-1) (Xv ())) : MvPowerSeries Unit ℂ_[p]) (phAt ph (Xv ()))) :
    Simeq (phAt ph (Xv ()) : MvPowerSeries Unit ℂ_[p]) 0 := by sorry
