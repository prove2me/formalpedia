-- Prove2me | Theorems.hex_4d.hex_01.Thm_PositivityTheory_Rg_Rs_SliceClasses_B_low_apply_ne
-- name    : PositivityTheory.Rg.Rs.SliceClasses.B_low_apply_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:39:16.518629+00:00
-- url     : https://prove2.me/theorems/4d0161c9-dc40-545e-87e1-587b28fe188e
-- title:
--   Slice Classes: B low apply ne
-- statement:
--   The Slice Classes construction uses the B low apply ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceB.lean#L55-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceB.lean#L55-L64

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

theorem PositivityTheory.Rg.Rs.SliceClasses.B_low_apply_ne (_hpq : p < q) (b : {x : PPos n {p, q} // ¬ IsTop p x} → R) {i j : Fin n}
    (h : B_low b i j ≠ 0) : p ≤ (i : ℕ) ∧ (i : ℕ) < q ∧ q ≤ (j : ℕ) := by sorry
