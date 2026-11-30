-- Prove2me | Theorems.hex_9d.hex_6d.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E2_admissible_tail_of_cons_mem
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.E2.admissible_tail_of_cons_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:06:24.18436+00:00
-- url     : https://prove2.me/theorems/9d6d76c5-0efd-51d4-b0bf-2573e26a6e49
-- title:
--   E2: admissible tail of cons mem
-- statement:
--   The E2 construction uses the admissible tail of cons mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/EulerIndependenceOfOrder.lean#L387-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/EulerIndependenceOfOrder.lean#L387-L398

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9b.hex_14.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerIndependenceOfOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E2
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]

theorem Formalism.MainNotions.V.Pf.V2.Calc.E2.admissible_tail_of_cons_mem [IsLocalRing B] (𝒜 : Deg k → Submodule B R) {d : Deg k} {s : R}
    {l : List (Deg k × R)} {J J' : Ideal R} (h : admitted 𝒜 ((d, s) :: l) J) (hJ : J ≤ J')
    (hs : s ∈ J') : admitted 𝒜 l J' := by sorry
