-- Prove2me | Theorems.hex_9a.hex_3f.Thm_ReciprocityTheory_ChartRestriction_L1_half_prod_norm
-- name    : ReciprocityTheory.ChartRestriction.L1.half_prod_norm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:53:50.969536+00:00
-- url     : https://prove2.me/theorems/9a3f6024-dd03-5ea6-bcc9-24462370371e
-- title:
--   L1: half prod norm
-- statement:
--   The L1 construction uses the half prod norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgLevel.lean#L28-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgLevel.lean#L28-L39

import Mathlib
import Definitions.hex_c7.hex_28.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnLat
import Definitions.hex_58.hex_b1.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgTorInt
import Definitions.hex_dc.hex_48.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnTwo
import Definitions.hex_27.hex_9b.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_KapUnit
import Definitions.hex_65.hex_7e.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormNatCastClOfNotDvd
import Definitions.hex_ac.hex_12.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgLevel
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

theorem ReciprocityTheory.ChartRestriction.L1.half_prod_norm (l : ℕ) [Fact l.Prime] (hl : l ≠ 2) (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l])
    (g2 g3 : ℂ_[l]) (hM : LatModel l L ι g2 g3) (S : Finset ℂ) (hS : F.IsKerReps L (l : ℂ) S)
    (hκ : ‖3 * ι (L.weierstrassP (L.ω₁ / 2)) ^ 2 - g2 / 4‖ = 1) :
    ‖(l : ℂ_[l]) ^ 2‖ * ∏ P ∈ S, ‖ι (L.weierstrassP (L.ω₁ / 2)) - ι (L.weierstrassP P)‖ = 1 := by sorry
