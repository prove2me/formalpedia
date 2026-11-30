-- Prove2me | Theorems.hex_5f.hex_bd.Thm_Formalism_MainNotions_V_Pf_V2_Calc_Std_span_le_irr_pow
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.Std.span_le_irr_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:07:42.096264+00:00
-- url     : https://prove2.me/theorems/5fbd9c1c-a1f0-5eac-9340-fc3afdf040fe
-- title:
--   Std: span le irr pow
-- statement:
--   The Std construction uses the span le irr pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L168-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L168-L179

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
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
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {𝒜 : Deg k → Submodule B R}

theorem Formalism.MainNotions.V.Pf.V2.Calc.Std.span_le_irr_pow [IsLocalRing B] (h : Std 𝒜) (N : ℕ) :
    ∀ m, 0 ≤ m → Ideal.span (𝒜 (m + N • ∑ i, e i) : Set R) ≤ Irr 𝒜 ^ N := by sorry
