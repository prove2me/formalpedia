-- Prove2me | Theorems.hex_73.hex_78.Thm_Formalism_MainNotions_LeviCoordinates_cn_kappaBoundAbs
-- name    : Formalism.MainNotions.LeviCoordinates.cn_kappaBoundAbs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:19:11.516144+00:00
-- url     : https://prove2.me/theorems/73788d71-b3fa-5f48-9173-2ee485637275
-- title:
--   Levi Coordinates: cn kappa Bound Abs
-- statement:
--   The Levi Coordinates construction uses the cn kappa Bound Abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnKappaBoundAbs.lean#L8-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnKappaBoundAbs.lean#L8-L116

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_ed.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnKappaBoundAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HermitianLatticeCounting.S7 Finset MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates

theorem Formalism.MainNotions.LeviCoordinates.cn_kappaBoundAbs : ∀ C : ℝ, 1 ≤ C → ∃ n₀ : ℕ, ∀ (n p q J a f dN : ℕ) (v res ℓ : ℝ), n₀ ≤ n → p + q = n → q ^ 2 ≤ n →
    1 ≤ a → a ≤ J → J ≤ q → 1 ≤ f → dN ≤ 2 * J * n → 1 / 2 ≤ v → 0 < ℓ → Real.log ℓ ≤ n → 0 ≤ res →
    res ≤ (C * ℓ) ^ (2 * f) →
    v ^ (-((f : ℝ) * dN / 2)) * C ^ (J * n * f) * res ^ a * ((C / p) ^ (J * (p - J)) * (J : ℝ) ^ ((J : ℝ) ^ 2 / 2)) ^ f ≤
      Real.exp (-(1 / 8 * J * n * f * Real.log n)) := by sorry
