-- Prove2me | Theorems.hex_64.hex_2a.Thm_GroundTheory_Automorphic_GJStandardL_integralIndicator_entriesAt_of_not
-- name    : GroundTheory.Automorphic.GJStandardL.integralIndicator_entriesAt_of_not
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:14:48.824409+00:00
-- url     : https://prove2.me/theorems/642aaca1-59f9-51b3-82f1-5f4081144650
-- title:
--   GJStandard L: integral Indicator entries At of not
-- statement:
--   The GJStandard L construction uses the integral Indicator entries At of not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLTensor.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLTensor.lean#L64-L73

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal GJMatrix GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJStandardL.integralIndicator_entriesAt_of_not {v : HeightOneSpectrum (𝓞 K)}
    {y : Fin n × Fin n → FiniteAdeleRing (𝓞 K) K} {ij : Fin n × Fin n}
    (h : y ij v ∉ v.adicCompletionIntegers K) :
    integralIndicator (v.adicCompletion K) n (entriesAt v y) = 0 := by sorry
