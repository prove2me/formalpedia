-- Prove2me | Theorems.hex_71.hex_51.Thm_Formalism_MainNotions_V_Pf_V2_Calc_genPiece_le
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.genPiece_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:07:07.858297+00:00
-- url     : https://prove2.me/theorems/71519095-8c6d-4da9-8471-a28b2ff017a6
-- title:
--   Calc: gen Piece le
-- statement:
--   The Calc construction uses the gen Piece le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L245-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L245-L251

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

theorem Formalism.MainNotions.V.Pf.V2.Calc.genPiece_le {F : GMod B R k} {T : Finset F.M} {dg : F.M → Deg k} {m : Deg k}
    {W : Submodule B F.M} (h : ∀ x ∈ T, ∀ a ∈ 𝒜 (m - dg x), a • x ∈ W) :
    genPiece 𝒜 F T dg m ≤ W := by sorry
