-- Prove2me | Theorems.hex_5b.hex_b0.Thm_ReciprocityTheory_ChartRestriction_L1_anIso_constantCoeff_dblInt
-- name    : ReciprocityTheory.ChartRestriction.L1.anIso_constantCoeff_dblInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:54:58.337377+00:00
-- url     : https://prove2.me/theorems/5bb02f00-37d4-5b82-ad5c-d23b23d9158b
-- title:
--   L1: an Iso constant Coeff dbl Int
-- statement:
--   The L1 construction uses the an Iso constant Coeff dbl Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgAnIso.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgAnIso.lean#L23-L26

import Mathlib
import Definitions.hex_fa.hex_90.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnWp
import Definitions.hex_4e.hex_0a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnIso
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
variable {K K' : Type} [Field K] [Field K'] (φ : K →+* K')

theorem ReciprocityTheory.ChartRestriction.L1.anIso_constantCoeff_dblInt (e : PowerSeries K) :
    PowerSeries.constantCoeff (C.dblInt e) = 0 := by sorry
