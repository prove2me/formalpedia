-- Prove2me | Theorems.hex_b8.hex_85.Thm_GlobalTheory_Dec_exists_pos_le_tau1_mul_of_mem_NA_of_isIsot
-- name    : GlobalTheory.Dec.exists_pos_le_tau1_mul_of_mem_NA_of_isIsot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:44:42.314165+00:00
-- url     : https://prove2.me/theorems/b8851ac1-292b-5e16-8812-6b9f6e1dab72
-- title:
--   Dec: exists pos le tau1 mul of mem NA of is Isot
-- statement:
--   The Dec construction uses the exists pos le tau1 mul of mem NA of is Isot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TruncatedLeastLatticeSizeBoundedBelowUnipotentRa.lean#L20-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TruncatedLeastLatticeSizeBoundedBelowUnipotentRa.lean#L20-L41

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Definitions.hex_90.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeLipschitzPropertiesStatement
import Definitions.hex_0d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeBoundedBelowUnipotentRa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.Dec

theorem GlobalTheory.Dec.exists_pos_le_tau1_mul_of_mem_NA_of_isIsot (I : AutInst) (W : Submodule I.E (Fin I.n → I.E)) (x : I.GA)
    (hW : I.IsIsot W) : ∃ c : ℝ, 0 < c ∧ ∀ m ∈ I.NA W, c ≤ tau1 I (m * x) := by sorry
