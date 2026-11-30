-- Prove2me | Theorems.hex_ac.hex_98.Thm_Formalism_MainNotions_LeviCoordinates_cnd_far_deep
-- name    : Formalism.MainNotions.LeviCoordinates.cnd_far_deep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:21:22.39304+00:00
-- url     : https://prove2.me/theorems/ac984768-4c80-5ed2-b5d3-203b7d0cd6dc
-- title:
--   Levi Coordinates: cnd far deep
-- statement:
--   The Levi Coordinates construction uses the cnd far deep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CNDAll.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CNDAll.lean#L12-L20

import Definitions.hex_ee.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndHsLeDist
import Definitions.hex_38.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfProved
import Definitions.hex_f3.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDAll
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

theorem Formalism.MainNotions.LeviCoordinates.cnd_far_deep (C Cq : ℝ) (hC : 1 ≤ C) (hCq : 0 ≤ Cq) (hCC : 16 * Cq ≤ C) :
    ∃ C₁₀ : ℝ, 1 ≤ C₁₀ ∧ ∀ C₁ ≥ C₁₀, ∀ (X : CData) (S : CSize X) (volK : ℝ) (n₀ : ℕ) (A : ℝ), 1 ≤ n₀ → X.HypB n₀ A →
      1 ≤ X.qq → X.FinVol → S.Strata → S.SepStep → S.DeepStepsQ volK C Cq →
      X.FarCount (X.Acnt C₁) (2 * (X.I.n : ℝ) ^ 2) (S.Mod C₁) ∧ ∀ A₁ : ℝ, 1 ≤ A₁ → X.DeepInt A₁ (S.Mod C₁) := by sorry
