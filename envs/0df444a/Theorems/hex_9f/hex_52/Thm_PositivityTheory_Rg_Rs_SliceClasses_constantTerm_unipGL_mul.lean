-- Prove2me | Theorems.hex_9f.hex_52.Thm_PositivityTheory_Rg_Rs_SliceClasses_constantTerm_unipGL_mul
-- name    : PositivityTheory.Rg.Rs.SliceClasses.constantTerm_unipGL_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:39:16.569541+00:00
-- url     : https://prove2.me/theorems/9f527675-3c47-5ffb-a705-8d37568fdf85
-- title:
--   Slice Classes: constant Term unip GL mul
-- statement:
--   The Slice Classes construction uses the constant Term unip GL mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceB.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceB.lean#L18-L23

import Definitions.hex_c8.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_BCountable
import Definitions.hex_37.hex_a0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped NumberField.AdeleRing
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SliceClasses
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem PositivityTheory.Rg.Rs.SliceClasses.constantTerm_unipGL_mul {r : ℕ} {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsLeftInvariant φ)
    (Y : UPos n r → AdeleRing (𝓞 K) K) (g : AdelicGLn.AdelicGL K n) :
    constantTerm r φ (unipGL Y * g) = constantTerm r φ g := by sorry
