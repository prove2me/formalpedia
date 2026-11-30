-- Prove2me | Theorems.hex_59.hex_22.Thm_GroundTheory_Automorphic_GJMatrix_integrable_mul_finiteAdelicChar_sum
-- name    : GroundTheory.Automorphic.GJMatrix.integrable_mul_finiteAdelicChar_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:43:42.461428+00:00
-- url     : https://prove2.me/theorems/592247f8-dd51-5738-bf6e-929b93c97443
-- title:
--   GJMatrix: integrable mul finite Adelic Char sum
-- statement:
--   The GJMatrix construction uses the integrable mul finite Adelic Char sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L226-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L226-L230

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing nonZeroDivisors Pointwise
noncomputable section
variable (K : Type*) [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable {K}

theorem GroundTheory.Automorphic.GJMatrix.integrable_mul_finiteAdelicChar_sum {f : (ι → 𝔸ᶠ[K]) → ℂ}
    (hf : Integrable f (finiteMeasurePi K)) (y : ι → 𝔸ᶠ[K]) :
    Integrable (fun x ↦ f x * (finiteAdelicChar K (∑ i, x i * y i) : ℂ)) (finiteMeasurePi K) := by sorry
