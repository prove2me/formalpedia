-- Prove2me | Theorems.hex_94.hex_31.Thm_PositivityTheory_Rg_Rs_SliceClasses_B_isFD
-- name    : PositivityTheory.Rg.Rs.SliceClasses.B_isFD
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:33:01.925145+00:00
-- url     : https://prove2.me/theorems/9431d7ca-751a-5d98-a9e7-60a39948770b
-- title:
--   Slice Classes: B is FD
-- statement:
--   The Slice Classes construction uses the B is FD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/BCountable.lean#L28-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/BCountable.lean#L28-L46

import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Definitions.hex_c8.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_BCountable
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
variable {ι : Type} [Fintype ι]

theorem PositivityTheory.Rg.Rs.SliceClasses.B_isFD : IsAddFundamentalDomain (B_lat K ι) (Set.univ.pi fun _ : ι => GroundTheory.Global.fundamentalSet K)
    (Measure.pi fun _ : ι => GroundTheory.Global.adeleMeasure K) := by sorry
