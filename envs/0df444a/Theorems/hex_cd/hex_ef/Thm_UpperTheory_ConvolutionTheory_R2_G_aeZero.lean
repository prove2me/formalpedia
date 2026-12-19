-- Prove2me | Theorems.hex_cd.hex_ef.Thm_UpperTheory_ConvolutionTheory_R2_G_aeZero
-- name    : UpperTheory.ConvolutionTheory.R2.G.aeZero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:53:32.860479+00:00
-- url     : https://prove2.me/theorems/cdefd63f-2133-5dba-b866-0dbe9d83d48e
-- title:
--   G: ae Zero
-- statement:
--   The G construction uses the ae Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianProducts/AeZero.lean#L36-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianProducts/AeZero.lean#L36-L65

import Definitions.hex_57.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_ExistsRowSec
import Definitions.hex_3c.hex_14.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_KkCpt
import Definitions.hex_8d.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_AeZero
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.G
open scoped Classical ENNReal nonZeroDivisors

theorem UpperTheory.ConvolutionTheory.R2.G.aeZero :
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (M : Meas F) (u : IdeleGroup F × G1 F → ℂ), ContinuousOn u (Set.univ ×ˢ KK F) → (∀ᵐ p ∂M.ν, u p = 0) →
    ∀ a, ∀ k ∈ KK F, u (a, k) = 0 := by sorry
