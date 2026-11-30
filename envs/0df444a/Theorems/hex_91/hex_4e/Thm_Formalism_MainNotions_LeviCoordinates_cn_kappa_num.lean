-- Prove2me | Theorems.hex_91.hex_4e.Thm_Formalism_MainNotions_LeviCoordinates_cn_kappa_num
-- name    : Formalism.MainNotions.LeviCoordinates.cn_kappa_num
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:19:12.019907+00:00
-- url     : https://prove2.me/theorems/914efa5c-e242-5228-9586-7f458e6095e8
-- title:
--   Levi Coordinates: cn kappa num
-- statement:
--   The Levi Coordinates construction uses the cn kappa num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnOneLtRd.lean#L17-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnOneLtRd.lean#L17-L60

import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Definitions.hex_3b.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnOneLtRd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.HermitianLatticeCounting.S7 (dimN Vsph)

theorem Formalism.MainNotions.LeviCoordinates.cn_kappa_num (Cv Cres : ℝ) (hCv : 1 ≤ Cv) : ∃ n₁ : ℕ, ∀ (a p q n0 f : ℕ) (j : Fin a → ℕ) (rd res : ℝ),
    n₁ ≤ p + q → q ≤ p → q ^ 2 ≤ p + q → (∀ x, 1 ≤ j x) → 1 ≤ a → ∑ x, j x ≤ q → p + q = n0 + 2 * ∑ x, j x → 1 ≤ f →
    1 < rd → Real.log (Real.log rd) ≤ ((p + q : ℕ) : ℝ) → 0 ≤ res → res ≤ (Cres * Real.log rd) ^ (2 * f) →
    cn_kapBd Cv j p q n0 f (rd / 2) res ≤
      Real.exp (-(1 / 8 * ((∑ x, j x : ℕ) : ℝ) * ((p + q : ℕ) : ℝ) * (f : ℝ) * Real.log ((p + q : ℕ) : ℝ))) := by sorry
