-- Prove2me | Theorems.hex_73.hex_3c.Thm_PositivityTheory_Rg_Rs_SliceClasses_A_lev_apply
-- name    : PositivityTheory.Rg.Rs.SliceClasses.A_lev_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:46:11.60815+00:00
-- url     : https://prove2.me/theorems/733c1ebd-76ad-5878-ae61-59585d0f801e
-- title:
--   Slice Classes: A lev apply
-- statement:
--   The Slice Classes construction uses the A lev apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceA.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceA.lean#L99-L103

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

theorem PositivityTheory.Rg.Rs.SliceClasses.A_lev_apply {R : Type} [CommRing R] {r s : ℕ} (m : GL (Fin r) R × GL (Fin s) R) (p q : Fin r ⊕ Fin s) :
    (lev R r s m : Matrix (Fin (r + s)) (Fin (r + s)) R) (GlobalTheory.SmGL.stdSum rfl p) (GlobalTheory.SmGL.stdSum rfl q) =
      fromBlocks (m.1 : Matrix (Fin r) (Fin r) R) 0 0 (m.2 : Matrix (Fin s) (Fin s) R) p q := by sorry
