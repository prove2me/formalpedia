-- Prove2me | Theorems.hex_6d.hex_dc.Thm_PositivityTheory_Rg_Rs_SliceClasses_A_lev_tor
-- name    : PositivityTheory.Rg.Rs.SliceClasses.A_lev_tor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:08:46.287783+00:00
-- url     : https://prove2.me/theorems/6ddc0972-7aa3-5f6b-9fed-42e9faaa8eb1
-- title:
--   Slice Classes: A lev tor
-- statement:
--   The Slice Classes construction uses the A lev tor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceA.lean#L105-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceA.lean#L105-L135

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliConstantTermVanishing
import Definitions.hex_93.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin Matrix
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.Reduction
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SliceClasses
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
set_option linter.unusedSectionVars false

theorem PositivityTheory.Rg.Rs.SliceClasses.A_lev_tor {r s : ℕ} (x : Fin r → ℝ) (y : Fin s → ℝ) :
    lev (Ad E) r s (An.tor E x, An.tor E y) =
      An.tor E fun i : Fin (r + s) => if h : (i : ℕ) < r then x ⟨i, h⟩ else y ⟨i - r, by omega⟩ := by sorry
