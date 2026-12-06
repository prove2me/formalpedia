-- Prove2me | Theorems.hex_a4.hex_13.Thm_GlobalTheory_CompanionTheory_RS_ColN_unfold_vec
-- name    : GlobalTheory.CompanionTheory.RS.ColN.unfold_vec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:16:42.406523+00:00
-- url     : https://prove2.me/theorems/a41393a9-28b7-5ddc-8c3b-faa1fa927408
-- title:
--   Col N: unfold vec
-- statement:
--   The Col N construction uses the unfold vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableInnerIBlkU.lean#L149-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableInnerIBlkU.lean#L149-L167

import Mathlib
import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableInnerIBlkU
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS GlobalTheory.CompanionTheory.RS.ColN
open PositivityTheory.AdelicQuotientData
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem GlobalTheory.CompanionTheory.RS.ColN.unfold_vec (ι : Type) [Fintype ι] (G : (ι → Ad E) → ℝ≥0∞) :
    ∫⁻ y, G y ∂vecMeasure E ι =
      ∑' c : ι → E, ∫⁻ x in vecDomain E ι, G (-x + fun t => algebraMap E (Ad E) (c t)) ∂vecMeasure E ι := by sorry
