-- Prove2me | Theorems.hex_6a.hex_3b.Thm_GlobalTheory_T_smooth_model_tensor_witt_comparison
-- name    : GlobalTheory.T.smooth_model_tensor_witt_comparison
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:05.536318+00:00
-- url     : https://prove2.me/theorems/6a3bc963-3348-509a-947d-af0ab5ccbac1
-- title:
--   T: smooth model tensor witt comparison
-- statement:
--   The T construction uses the smooth model tensor witt comparison property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothModelTensorWittComparisonStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothModelTensorWittComparisonStatement.lean#L8-L9

import Mathlib
import Definitions.hex_4b.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothModelTensorWittComparison
import Definitions.hex_64.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_BWMorL
import Definitions.hex_7c.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothModelTensorWittComparisonStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smooth_model_tensor_witt_comparison : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : Res l K) (M : Model l K), M.Sm → ∀ j n, Tens (WittVector l r.k) (N := fun _ : Unit => AW r) (M := fun _ => (Wc.HS l (B.schFn M.p) r.ρ j).M n) (M' := Mid.HM r M n j) fun _ a y => idA r a • bWL r M n j y := by sorry
