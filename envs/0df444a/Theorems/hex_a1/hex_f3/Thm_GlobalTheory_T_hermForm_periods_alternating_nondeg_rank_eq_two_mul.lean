-- Prove2me | Theorems.hex_a1.hex_f3.Thm_GlobalTheory_T_hermForm_periods_alternating_nondeg_rank_eq_two_mul
-- name    : GlobalTheory.T.hermForm_periods_alternating_nondeg_rank_eq_two_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:51:16.017702+00:00
-- url     : https://prove2.me/theorems/a1f3dbff-1dd5-5328-86fb-242279438849
-- title:
--   T: herm Form periods alternating nondeg rank eq two mul
-- statement:
--   The T construction uses the herm Form periods alternating nondeg rank eq two mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermFormPeriodsAlternatingNondegRankEqTwoMulStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermFormPeriodsAlternatingNondegRankEqTwoMulStatement.lean#L12-L13

import Mathlib
import Definitions.hex_d9.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermFormPeriodsAlternatingNondegRankEqTwoMul
import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_32.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermFormPeriodsAlternatingNondegRankEqTwoMulStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hermForm_periods_alternating_nondeg_rank_eq_two_mul : ∀ (g r : ℕ) (x : Fin r → Fin g → ℂ) (M : Matrix (Fin r) (Fin r) ℝ) (Hm : Matrix (Fin g) (Fin g) ℂ), LinearIndependent ℝ x → Submodule.span ℝ (Set.range x) = ⊤ → Hm.IsHermitian → (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re) → (∀ i j, (hermForm Hm (x i) (x j)).im = M i j) → Mᵀ = -M ∧ M.det ≠ 0 ∧ r = 2 * g := by sorry
