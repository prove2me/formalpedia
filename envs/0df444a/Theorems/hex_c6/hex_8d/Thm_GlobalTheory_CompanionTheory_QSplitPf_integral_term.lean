-- Prove2me | Theorems.hex_c6.hex_8d.Thm_GlobalTheory_CompanionTheory_QSplitPf_integral_term
-- name    : GlobalTheory.CompanionTheory.QSplitPf.integral_term
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:37:48.221491+00:00
-- url     : https://prove2.me/theorems/c68d2716-5445-57dd-9eb4-211e0e527274
-- title:
--   QSplit Pf: integral term
-- statement:
--   The QSplit Pf construction uses the integral term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean#L221-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean#L221-L244

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantOfRightInv
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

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
variable {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]

theorem GlobalTheory.CompanionTheory.QSplitPf.integral_term (β : Measure B) [β.IsHaarMeasure] (K U : Subgroup B) (hKo : IsOpen (K : Set B))
    (hKc : IsCompact (K : Set B)) (hU : IsOpen (U : Set B)) (F : B → ℂ) (hF : ∀ u ∈ U, ∀ y, F (y * u) = F y)
    (q : B) (c : ℂ) :
    Integrable (fun y => if q⁻¹ * y ∈ K then F y * c else 0) β ∧
    ∫ y, (if q⁻¹ * y ∈ K then F y * c else 0) ∂β = (β.real K : ℂ) * avg (fun k : K => F (q * k)) * c := by sorry
