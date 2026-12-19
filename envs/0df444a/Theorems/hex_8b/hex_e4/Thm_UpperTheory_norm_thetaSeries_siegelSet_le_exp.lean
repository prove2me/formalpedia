-- Prove2me | Theorems.hex_8b.hex_e4.Thm_UpperTheory_norm_thetaSeries_siegelSet_le_exp
-- name    : UpperTheory.norm_thetaSeries_siegelSet_le_exp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:08:04.289197+00:00
-- url     : https://prove2.me/theorems/8be402ff-7860-5536-a07f-76597c0f03d9
-- title:
--   Upper Theory: norm theta Series siegel Set le exp
-- statement:
--   The Upper Theory construction uses the norm theta Series siegel Set le exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/NormThetaSeriesSiegelSetLeExp.lean#L92-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/NormThetaSeriesSiegelSetLeExp.lean#L92-L168

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_1a.hex_98.Def_Development_AutomorphicArithmetic_WhittakerHecke_SummableTsumInvOneAddHeightPowLe
import Definitions.hex_75.hex_ca.Def_Development_AutomorphicArithmetic_WhittakerHecke_SchwartzBruhatTranslateDecayBound
import Definitions.hex_e1.hex_43.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsCommonDenomOfIsCompactUnipotentTranslates
import Definitions.hex_ef.hex_f1.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsRatMulIdeleFinitePartMemCompactOfLeNorm
import Definitions.hex_11.hex_00.Def_Development_AutomorphicArithmetic_WhittakerHecke_NormThetaSeriesSiegelSetLeExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.QuaternionSwap

theorem UpperTheory.norm_thetaSeries_siegelSet_le_exp :
    ∀ (Φ : (Fin 2 → A ℚ) → ℂ), Φ ∈ schwartzBruhatPi ℚ (Fin 2) → ∀ (C : Set (GL (Fin 2) (A ℚ))), IsCompact C → ∀ (c : ℝ), 0 < c → ∀ n : ℕ,
        ∃ (r : ℕ) (B : ℝ), ∀ t : ℝ, 0 ≤ t → ∀ (b : A ℚ) (a : (A ℚ)ˣ), ∀ k ∈ C, c ≤ ab a →
          ‖ThR Φ t (gl (nU b * mD a) * k)‖ ≤ B * Real.exp (-((n : ℝ) * t)) * ab a ^ r := by sorry
