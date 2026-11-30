-- Prove2me | Theorems.hex_c1.hex_74.Thm_PositivityTheory_Rg_Rs_SliceClasses_B_block_sub
-- name    : PositivityTheory.Rg.Rs.SliceClasses.B_block_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:39:58.23185+00:00
-- url     : https://prove2.me/theorems/c17495d8-202b-5600-a1c4-de26ea36e5cb
-- title:
--   Slice Classes: B block sub
-- statement:
--   The Slice Classes construction uses the B block sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceB.lean#L118-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceB.lean#L118-L129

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
variable {p q : ℕ} {R : Type*} [CommRing R]

theorem PositivityTheory.Rg.Rs.SliceClasses.B_block_sub (hpq : p < q) (b : {x : PPos n {p, q} // ¬ IsTop p x} → R) (A : UPos n p → R) :
    blockEntry (A - B_ell b A) = blockEntry A - blockEntry A * B_low b := by sorry
