-- Prove2me | Theorems.hex_c0.hex_ff.Thm_GlobalTheory_CompanionTheory_QSplitPf_setIntegral_subgroup
-- name    : GlobalTheory.CompanionTheory.QSplitPf.setIntegral_subgroup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:38:19.391477+00:00
-- url     : https://prove2.me/theorems/c0ff9f55-17ce-5bb6-9ae3-19a22056c1bb
-- title:
--   QSplit Pf: set Integral subgroup
-- statement:
--   The QSplit Pf construction uses the set Integral subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean#L32-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean#L32-L121

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantOfRightInv
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.BCT PositivityTheory.Rg.BcB.G8
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QSplitPf
variable {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
variable [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]

theorem GlobalTheory.CompanionTheory.QSplitPf.setIntegral_subgroup (β : Measure B) [β.IsHaarMeasure] (K U : Subgroup B) (hKo : IsOpen (K : Set B))
    (hKc : IsCompact (K : Set B)) (hU : IsOpen (U : Set B)) (f : B → ℂ) (hf : ∀ u ∈ U, ∀ y, f (y * u) = f y) :
    ∫ y in (K : Set B), f y ∂β = (β.real K : ℂ) * avg (fun k : K => f k) := by sorry
