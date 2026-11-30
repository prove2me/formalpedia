-- Prove2me | Theorems.hex_87.hex_59.Thm_Formalism_MainNotions_V_Pf_V2_Calc_euler_char_all_zero
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.euler_char_all_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:15:25.693219+00:00
-- url     : https://prove2.me/theorems/87591447-b071-5d61-b5ee-6b57f0e90e20
-- title:
--   Calc: euler char all zero
-- statement:
--   The Calc construction uses the euler char all zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/SumPowersetFinSucc.lean#L29-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/SumPowersetFinSucc.lean#L29-L69

import Definitions.hex_cb.hex_a4.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerZeroSectionVanishing
import Definitions.hex_cf.hex_b5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_SumPowersetFinSucc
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
open Finset
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]

theorem Formalism.MainNotions.V.Pf.V2.Calc.euler_char_all_zero (ts : List (Deg k × R)) : ∀ (F : GMod B R k),
    (∀ p ∈ ts, ∀ x : F.M, p.2 • x = 0) → ∀ m,
      chi ts F m = ∑ I ∈ (Finset.univ : Finset (Fin ts.length)).powerset,
        (-1 : ℤ) ^ I.card * ((Module.length B (F.gr (m - ∑ i ∈ I, (ts.get i).1))).toNat : ℤ) := by sorry
