-- Prove2me | Theorems.hex_b2.hex_21.Thm_PositivityTheory_Rg_Rs_SliceClasses_B_per
-- name    : PositivityTheory.Rg.Rs.SliceClasses.B_per
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:39:20.744807+00:00
-- url     : https://prove2.me/theorems/b221304d-e140-57f8-920b-bd54caee3274
-- title:
--   Slice Classes: B per
-- statement:
--   The Slice Classes construction uses the B per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceB.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceB.lean#L13-L16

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

theorem PositivityTheory.Rg.Rs.SliceClasses.B_per {r : ℕ} {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsLeftInvariant φ) (g : AdelicGLn.AdelicGL K n)
    (ξ : UPos n r → K) (x : UPos n r → 𝔸[K]) :
    φ (unipGL (fun i => algebraMap K 𝔸[K] (ξ i) + x i) * g) = φ (unipGL x * g) := by sorry
