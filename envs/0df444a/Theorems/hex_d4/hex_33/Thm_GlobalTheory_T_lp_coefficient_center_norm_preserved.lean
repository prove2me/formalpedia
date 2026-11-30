-- Prove2me | Theorems.hex_d4.hex_33.Thm_GlobalTheory_T_lp_coefficient_center_norm_preserved
-- name    : GlobalTheory.T.lp_coefficient_center_norm_preserved
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:49:07.34101+00:00
-- url     : https://prove2.me/theorems/d4332f8c-a330-508c-b7d3-3506c1713886
-- title:
--   T: lp coefficient center norm preserved
-- statement:
--   The T construction uses the lp coefficient center norm preserved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LpCoefficientCenterNormPreservedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LpCoefficientCenterNormPreservedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_40.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LpCoefficientCenterNormPreserved
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_5e.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LpCoefficientCenterNormPreservedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lp_coefficient_center_norm_preserved : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∀ (N : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V) (p : ℝ), CoeffLp p π → ∀ z ∈ Subgroup.center (GL (Fin N) k), ∀ (v : V) (l : Module.Dual ℂ V), IsOpen {g : GL (Fin N) k | l ∘ₗ π g = l} → ‖l (π z v)‖ = ‖l v‖ := by sorry
