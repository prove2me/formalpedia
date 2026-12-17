-- Prove2me | Theorems.hex_7a.hex_9c.Thm_GlobalTheory_T_poincareNorm_coordinateVector_mul_length_le_five
-- name    : GlobalTheory.T.poincareNorm_coordinateVector_mul_length_le_five
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:12:22.114064+00:00
-- url     : https://prove2.me/theorems/7a9c1f5c-8be3-5bfe-9491-34c1022775d5
-- title:
--   T: poincare Norm coordinate Vector mul length le five
-- statement:
--   The T construction uses the poincare Norm coordinate Vector mul length le five property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PoincareNormCoordinateVectorMulLengthLeFiveStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PoincareNormCoordinateVectorMulLengthLeFiveStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f6.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PoincareNormCoordinateVectorMulLengthLeFive
import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_cf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PoincareNormCoordinateVectorMulLengthLeFiveStatement
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.poincareNorm_coordinateVector_mul_length_le_five : ∀ (n a : ℕ) (ha : a ≤ n) (ρ : ℝ), ρ ≤ 1 / 2 → ∀ v : ReciprocityTheory.L2DbarEstimates.V n, v.ofLp ∈ GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram.punctured ha ρ → ∀ k : Fin n, GlobalTheory.HermFrame.gnorm (GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram.poincareGram a v.ofLp) (Pi.single k 1) * GlobalTheory.GoodMetric.poinWt (Finset.univ.map (Fin.castLEEmb ha)) v k ≤ 5 := by sorry
