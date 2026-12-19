-- Prove2me | Theorems.hex_93.hex_53.Thm_UpperTheory_measurePreserving_idele_scale_and_conj_on_maximalCompact
-- name    : UpperTheory.measurePreserving_idele_scale_and_conj_on_maximalCompact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T01:20:45.621295+00:00
-- url     : https://prove2.me/theorems/9353d8cb-4b6d-5dcf-8631-b5b487b09f0a
-- title:
--   Upper Theory: measure Preserving idele scale and conj on maximal Compact
-- statement:
--   The Upper Theory construction uses the measure Preserving idele scale and conj on maximal Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/MeasurePreservingIdeleScaleAndConjOnMaximalCompa.lean#L9-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/MeasurePreservingIdeleScaleAndConjOnMaximalCompa.lean#L9-L28

import Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
import Definitions.hex_1c.hex_03.Def_Development_AutomorphicArithmetic_WhittakerHecke_MaximalCompactMeasureMapConjDiagEq
import Definitions.hex_e8.hex_df.Def_Development_AutomorphicArithmetic_WhittakerHecke_MeasurePreservingIdeleScaleAndConjOnMaximalCompa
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
open scoped Classical ENNReal NNReal
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)

theorem UpperTheory.measurePreserving_idele_scale_and_conj_on_maximalCompact :
    ∀ (M₀ : Meas ℚ) (t : ℝ) (u : IdeleGroup ℚ), u ∈ UU →
        MeasurePreserving (fun p : IdeleGroup ℚ × G1 ℚ => (Un.aa t u p.1, cD u p.2)) M₀.ν M₀.ν ∧
        MeasurableEmbedding (fun p : IdeleGroup ℚ × G1 ℚ => (Un.aa t u p.1, cD u p.2)) := by sorry
