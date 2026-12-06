-- Prove2me | Theorems.hex_62.hex_85.Thm_GlobalTheory_T_latticeGaussianSumOfLength_eq_tsum_stabilizer_cosets
-- name    : GlobalTheory.T.latticeGaussianSumOfLength_eq_tsum_stabilizer_cosets
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:37:33.697773+00:00
-- url     : https://prove2.me/theorems/628563f6-87f2-549a-99b0-aa1964b90196
-- title:
--   T: lattice Gaussian Sum Of Length eq tsum stabilizer cosets
-- statement:
--   The T construction uses the lattice Gaussian Sum Of Length eq tsum stabilizer cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeGaussianSumOfLengthEqTsumStabilizerCosetsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeGaussianSumOfLengthEqTsumStabilizerCosetsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeGaussianSumOfLengthEqTsumStabilizerCosets
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeGaussianSumOfLengthEqTsumStabilizerCosetsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.latticeGaussianSumOfLength_eq_tsum_stabilizer_cosets : ∀ (I : AutInst) (s : Bool) (x : Fin I.n → I.E), star x ⬝ᵥ (I.J *ᵥ x) = sgn I.E s → ∃ (ι : Type) (_ : Countable ι) (r : ι → I.GA), (∀ i, r i ∈ I.GFset) ∧ (∀ γ ∈ I.GFset, ∃! i, γ * (r i)⁻¹ ∈ stabF I x) ∧ ∀ g, gaussSum I (sgn I.E s) g = ∑' i, gaussAt I x (r i * g) := by sorry
