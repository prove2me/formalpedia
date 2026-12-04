-- Prove2me | Theorems.hex_b0.hex_b2.Thm_GroundTheory_Automorphic_GJMatrix_finiteFourierPi_finiteFourierPi
-- name    : GroundTheory.Automorphic.GJMatrix.finiteFourierPi_finiteFourierPi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:44:00.568483+00:00
-- url     : https://prove2.me/theorems/b0b26987-b99c-53b4-ad48-5690d0bbce89
-- title:
--   GJMatrix: finite Fourier Pi finite Fourier Pi
-- statement:
--   The GJMatrix construction uses the finite Fourier Pi finite Fourier Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L281-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L281-L304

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

theorem GroundTheory.Automorphic.GJMatrix.finiteFourierPi_finiteFourierPi {f : (ι → 𝔸ᶠ[K]) → ℂ}
    (hf : f ∈ finiteSchwartzBruhatPi K) :
    finiteFourierPi K (finiteFourierPi K f) = fun x ↦ f (-x) := by sorry
