-- Prove2me | Theorems.hex_65.hex_5c.Thm_Kyprianou_Ch09_Games_correctedGameSaddleVerificationV2
-- name    : Kyprianou.Ch09.Games.correctedGameSaddleVerificationV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:24:55.357917+00:00
-- url     : https://prove2.me/theorems/655cd43e-6025-5239-ad6a-f2b6d9f1b166
-- title:
--   Lemma 9.13 (corrected): saddle verification with compatible terminal payoffs
-- statement:
--   Under the actual integrable bound and compatibility of the candidate terminal limits with the specified payoff when neither player stops, the original finite contact and stopped submartingale and supermartingale conditions imply the true Dynkin game value and saddle inequalities.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_d3.hex_d2.Def_Kyprianou_Ch09_SourceVerification
import Definitions.hex_8c.hex_2c.Def_Kyprianou_Ch09_GameCutoff
import Theorems.hex_60.hex_f8.Thm_Kyprianou_Ch09_Games_gameValueFromBoundsV1
import Theorems.hex_28.hex_08.Thm_Kyprianou_Ch09_Games_discountedCandidateBeforeStopV1
import Theorems.hex_f4.hex_da.Thm_Kyprianou_Ch09_Games_gameCutoffComparisonV1
import Theorems.hex_a9.hex_34.Thm_Kyprianou_Ch09_Games_gameCutoffExpectationV1
import Theorems.hex_58.hex_14.Thm_Kyprianou_Ch09_Games_boundedDominatedSubmartingaleStoppingV1
import Theorems.hex_d3.hex_96.Thm_Kyprianou_Ch09_boundedAEStoppedEvaluationV1
import Theorems.hex_df.hex_bc.Thm_Kyprianou_Ch09_boundedRightContinuousSupermartingaleStoppingV1

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open Kyprianou.Ch09.B1 Kyprianou.Ch09.Games
open scoped NNReal

theorem Kyprianou.Ch09.Games.correctedGameSaddleVerificationV2 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q : ℝ) (G H V : ℝ → ℝ)
    (τs σs : ℝ → Ω → WithTop ℝ≥0) (termG termH : ℝ → Ω → ℝ)
    (hX : SourceModel P X F) (hq : 0 ≤ q) (hGH : GamePayoffDomain G H)
    (hEnvelope : ∀ x : ℝ, ∃ M : Ω → ℝ, Integrable M P ∧
      ∀ᵐ w ∂P, ∀ t : ℝ≥0, Real.exp (-q*(t:ℝ)) * H (x + X t w) ≤ M w)
    (hTermG : ∀ x, ∀ᵐ w ∂P, σs x w = ⊤ →
      Tendsto (fun t : ℝ≥0 => Real.exp (-q*(t:ℝ)) * G (x + X t w)) atTop (𝓝 (termG x w)))
    (hTermV : ∀ x, ∀ᵐ w ∂P, τs x w = ⊤ →
      Tendsto (fun t : ℝ≥0 => Real.exp (-q*(t:ℝ)) * V (x + X t w)) atTop (𝓝 (termG x w)))
    (hτs : ∀ x, AdmissibleStop F (τs x)) (hσs : ∀ x, AdmissibleStop F (σs x))
    (hLo : ∀ x : ℝ, G x ≤ V x) (hHi : ∀ x : ℝ, V x ≤ H x)
    (hMG : ∀ x, ∀ᵐ w ∂P, ∀ t : ℝ≥0, τs x w = ↑t → V (x + X t w) = G (x + X t w))
    (hMH : ∀ x, ∀ᵐ w ∂P, ∀ t : ℝ≥0, σs x w = ↑t → V (x + X t w) = H (x + X t w))
    (hSub : ∀ x, Submartingale (stoppedDiscountedValue X V q x (τs x)) F P)
    (hSuper : ∀ x, Supermartingale (stoppedDiscountedValue X V q x (σs x)) F P)
    (hRτ : ∀ x, ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt
      (fun s : ℝ≥0 => stoppedDiscountedValue X V q x (τs x) s w) (Ici t) t)
    (hRσ : ∀ x, ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt
      (fun s : ℝ≥0 => stoppedDiscountedValue X V q x (σs x) s w) (Ici t) t) :
    ∀ x : ℝ,
      genericGameValue P F X G H q x (termG x) (termH x) = V x ∧
      (∀ τ σ : Ω → WithTop ℝ≥0, AdmissibleStop F τ → AdmissibleStop F σ →
        (∫ w, gameGain X G H q x (termG x) (termH x) τ (σs x) w ∂P) ≤
        (∫ w, gameGain X G H q x (termG x) (termH x) (τs x) (σs x) w ∂P) ∧
        (∫ w, gameGain X G H q x (termG x) (termH x) (τs x) (σs x) w ∂P) ≤
        (∫ w, gameGain X G H q x (termG x) (termH x) (τs x) σ w ∂P)) := by sorry
