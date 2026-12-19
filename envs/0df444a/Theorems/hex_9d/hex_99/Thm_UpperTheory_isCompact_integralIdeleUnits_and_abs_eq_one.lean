-- Prove2me | Theorems.hex_9d.hex_99.Thm_UpperTheory_isCompact_integralIdeleUnits_and_abs_eq_one
-- name    : UpperTheory.isCompact_integralIdeleUnits_and_abs_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:57:56.492657+00:00
-- url     : https://prove2.me/theorems/9d992fd9-fe4a-5b07-98e8-ca2f37a072ca
-- title:
--   Upper Theory: is Compact integral Idele Units and abs eq one
-- statement:
--   The Upper Theory construction uses the is Compact integral Idele Units and abs eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IsCompactIntegralIdeleUnitsAndAbsEqOne.lean#L63-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IsCompactIntegralIdeleUnitsAndAbsEqOne.lean#L63-L81

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_a2.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_BddInt
import Definitions.hex_3c.hex_14.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_KkCpt
import Definitions.hex_07.hex_f6.Def_Development_AutomorphicArithmetic_WhittakerHecke_IsCompactIntegralIdeleUnitsAndAbsEqOne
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

theorem UpperTheory.isCompact_integralIdeleUnits_and_abs_eq_one :
    IsCompact UU ∧ ∀ u ∈ UU, ab u = 1 := by sorry
