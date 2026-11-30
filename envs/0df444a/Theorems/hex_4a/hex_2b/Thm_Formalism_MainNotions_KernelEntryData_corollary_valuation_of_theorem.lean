-- Prove2me | Theorems.hex_4a.hex_2b.Thm_Formalism_MainNotions_KernelEntryData_corollary_valuation_of_theorem
-- name    : Formalism.MainNotions.KernelEntryData.corollary_valuation_of_theorem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:01:45.648032+00:00
-- url     : https://prove2.me/theorems/4a2b33bc-0fb7-5d88-93fc-6098738964f0
-- title:
--   Kernel Entry Data: corollary valuation of theorem
-- statement:
--   The Kernel Entry Data construction uses the corollary valuation of theorem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/KernelEntryData.lean#L211-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/KernelEntryData.lean#L211-L212

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KernelEntryData
open Formalism.BasicNotions Formalism.MainNotions.G Finset
variable (p : ℕ) {Kc : Type} [Field Kc] (Oc : Subring Kc) (Sh : Shape)

theorem Formalism.MainNotions.KernelEntryData.corollary_valuation_of_theorem {rb : ℕ} {nu : Sh.Wt} {Th : MvPowerSeries Sh.ZV Kc} (h : ValuationOneKernel p Oc Sh rb nu Th) :
    KernelValuationBoundGains p Oc Sh rb nu Th := by sorry
