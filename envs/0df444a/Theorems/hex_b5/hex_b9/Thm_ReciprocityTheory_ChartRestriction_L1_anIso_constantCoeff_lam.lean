-- Prove2me | Theorems.hex_b5.hex_b9.Thm_ReciprocityTheory_ChartRestriction_L1_anIso_constantCoeff_lam
-- name    : ReciprocityTheory.ChartRestriction.L1.anIso_constantCoeff_lam
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:33:50.004267+00:00
-- url     : https://prove2.me/theorems/b5b97cf0-c3bd-5a30-bfc9-29c502eb01a9
-- title:
--   L1: an Iso constant Coeff lam
-- statement:
--   The L1 construction uses the an Iso constant Coeff lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgAnIso.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgAnIso.lean#L33-L35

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

theorem ReciprocityTheory.ChartRestriction.L1.anIso_constantCoeff_lam (e : PowerSeries K) (s2 : K) :
    PowerSeries.constantCoeff (C.lam e s2) = 0 := by sorry
