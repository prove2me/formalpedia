-- Prove2me | Theorems.hex_6b.hex_b0.Thm_GroundTheory_Automorphic_GJMatrix_finiteFourierPi_finiteTensor
-- name    : GroundTheory.Automorphic.GJMatrix.finiteFourierPi_finiteTensor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:07:29.787684+00:00
-- url     : https://prove2.me/theorems/6bb095c6-89ef-45fd-b97d-5eb16513cb54
-- title:
--   GJMatrix: finite Fourier Pi finite Tensor
-- statement:
--   The GJMatrix construction uses the finite Fourier Pi finite Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L250-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L250-L260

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

theorem GroundTheory.Automorphic.GJMatrix.finiteFourierPi_finiteTensor (g : ι → 𝔸ᶠ[K] → ℂ) :
    finiteFourierPi K (finiteTensor g) = finiteTensor fun i ↦ finiteFourier K (g i) := by sorry
