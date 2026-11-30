-- Prove2me | Theorems.hex_9c.hex_60.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_sigmaFinite_of_unfold
-- name    : Formalism.MainNotions.S.Pv.AmpDDPf.sigmaFinite_of_unfold
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:41:12.847608+00:00
-- url     : https://prove2.me/theorems/9c606ff0-aae7-5378-8528-dfd90fe17a6e
-- title:
--   Amp DDPf: sigma Finite of unfold
-- statement:
--   The Amp DDPf construction uses the sigma Finite of unfold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/SigmaFiniteOfUnfold.lean#L18-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/SigmaFiniteOfUnfold.lean#L18-L57

import Definitions.hex_ce.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FdegOfSchur
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_c8.hex_8d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_SigmaFiniteOfUnfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
variable {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]

theorem Formalism.MainNotions.S.Pv.AmpDDPf.sigmaFinite_of_unfold (M : Measure X) [SigmaFinite M] (ν : Measure Y) (μ : Measure A) [SFinite μ]
    (hμ : μ ≠ 0) (m : Y × A → X) (hm : Measurable m)
    (h : ∀ f : X → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂M = ∫⁻ y, ∫⁻ a, f (m (y, a)) ∂μ ∂ν) :
    SigmaFinite ν := by sorry
