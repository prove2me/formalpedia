-- Prove2me | Theorems.hex_bf.hex_ce.Thm_GlobalTheory_ExtCharInt_integral_extChar
-- name    : GlobalTheory.ExtCharInt.integral_extChar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:05:05.268333+00:00
-- url     : https://prove2.me/theorems/bfceb27b-6c77-5ac5-8b54-94bbbbbfeeee
-- title:
--   Ext Char Int: integral ext Char
-- statement:
--   The Ext Char Int construction uses the integral ext Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocallyIntegrableSnd.lean#L31-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocallyIntegrableSnd.lean#L31-L79

import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Definitions.hex_16.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyIntegrableSnd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_2f.hex_fe.Thm_GlobalTheory_DSSU_borelSpace_SUJ
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.SUChar
open GlobalTheory.Orb (ujMat ujRep CcMat IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset Ext)
open GlobalTheory.SqIntSU (scalarMul circleHaar)
noncomputable section
open GlobalTheory GlobalTheory.ExtCharInt
attribute [local instance] GlobalTheory.SqIntSU.circleBorelMS GlobalTheory.SqIntSU.circleBorelSpace GlobalTheory.SqIntSU.circleHaar_isHaar
  GlobalTheory.SqIntSU.circleHaar_finite GlobalTheory.SqIntSU.locallyCompact_special GlobalTheory.SqIntSU.secondCountable_special
  GlobalTheory.SqIntSU.sigmaCompact_special GlobalTheory.DSSU.borelSpace_SUJ

theorem GlobalTheory.ExtCharInt.integral_extChar : ∀ (n : ℕ) [NeZero n] (ε : Fin n → Bool) (μ' : Measure (SUJ ε)) [μ'.IsHaarMeasure] (m : ℤ) (Θ' : SUJ ε → ℂ), LocallyIntegrable Θ' μ' → LocallyIntegrable (GlobalTheory.ExtChar.extChar ε m Θ') (letI := GlobalTheory.SqIntSU.circleBorelMS; Measure.map (scalarMul ε) (circleHaar.prod μ')) → ∀ f : UJ ε → ℂ, Continuous f → HasCompactSupport f → ∫ x, f x * GlobalTheory.ExtChar.extChar ε m Θ' x ∂(letI := GlobalTheory.SqIntSU.circleBorelMS; Measure.map (scalarMul ε) (circleHaar.prod μ')) = ∫ g, (∫ z, f (scalarMul ε (z, g)) * (z : ℂ) ^ m ∂circleHaar) * Θ' g ∂μ' := by sorry
