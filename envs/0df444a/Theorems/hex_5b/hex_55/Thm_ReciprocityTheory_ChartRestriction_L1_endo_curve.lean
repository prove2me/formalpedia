-- Prove2me | Theorems.hex_5b.hex_55.Thm_ReciprocityTheory_ChartRestriction_L1_endo_curve
-- name    : ReciprocityTheory.ChartRestriction.L1.endo_curve
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:09:15.222756+00:00
-- url     : https://prove2.me/theorems/5b55268c-bc09-4967-a53e-7bef1a8a679b
-- title:
--   L1: endo curve
-- statement:
--   The L1 construction uses the endo curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgAnEndo.lean#L11-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgAnEndo.lean#L11-L47

import Mathlib
import Definitions.hex_29.hex_06.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnTrans
import Definitions.hex_cb.hex_0b.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnEndo
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
open Formalism.L2.Th1

theorem ReciprocityTheory.ChartRestriction.L1.endo_curve (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (α : ℂ)
    (S : Finset ℂ) (hα : α ≠ 0) (hst : F.MulStable L α) (hS : F.IsKerReps L α S) :
    ∃ neg : S → S, C.IsEndoCurve (A.shortW (ι L.g₂) (ι L.g₃)) neg
      (fun P : S => ι (L.weierstrassP (P : ℂ))) (fun P : S => ι (L.derivWeierstrassP (P : ℂ)) / 2)
      (ι α) := by sorry
