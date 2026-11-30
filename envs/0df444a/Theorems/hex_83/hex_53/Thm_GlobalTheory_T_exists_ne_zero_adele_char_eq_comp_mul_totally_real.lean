-- Prove2me | Theorems.hex_83.hex_53.Thm_GlobalTheory_T_exists_ne_zero_adele_char_eq_comp_mul_totally_real
-- name    : GlobalTheory.T.exists_ne_zero_adele_char_eq_comp_mul_totally_real
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:30:20.302212+00:00
-- url     : https://prove2.me/theorems/8353dcf3-49fe-502a-af5d-aa67e3a97deb
-- title:
--   T: exists ne zero adele char eq comp mul totally real
-- statement:
--   The T construction uses the exists ne zero adele char eq comp mul totally real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNeZeroAdeleCharEqCompMulTotallyRealStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNeZeroAdeleCharEqCompMulTotallyRealStatement.lean#L7-L8

import Mathlib
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_23.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyRealStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_ne_zero_adele_char_eq_comp_mul_totally_real : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (ψ ψ' : AddChar (AF F) ℂ), IsCharAF F ψ → IsCharAF F ψ' → ∃ a : F, a ≠ 0 ∧ ∀ x, ψ' x = ψ (algebraMap F (AF F) a * x) := by sorry
