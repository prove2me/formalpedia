-- Prove2me | Theorems.hex_8d.hex_20.Thm_GroundTheory_Automorphic_GJMatrix_adelicChar_sum_mul_eq_pi
-- name    : GroundTheory.Automorphic.GJMatrix.adelicChar_sum_mul_eq_pi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:19:25.200049+00:00
-- url     : https://prove2.me/theorems/8d20ce3a-b801-5138-8f66-9c6b7680a867
-- title:
--   GJMatrix: adelic Char sum mul eq pi
-- statement:
--   The GJMatrix construction uses the adelic Char sum mul eq pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L74-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L74-L82

import Mathlib
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_3f.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixInfinite
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure
  Filter
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.GJMatrix.adelicChar_sum_mul_eq_pi (x y : ι → 𝔸[K]) :
    (adelicChar K (∑ i, x i * y i) : ℂ) =
      (𝐞 (-mixedPairingPi K (infPartPi x) (infPartPi y)) : ℂ) *
        (finiteAdelicChar K (∑ i, finPartPi x i * finPartPi y i) : ℂ) := by sorry
