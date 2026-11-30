-- Prove2me | Theorems.hex_53.hex_9d.Thm_PositivityTheory_UnitaryDecomposition_DecA_kOp_apply
-- name    : PositivityTheory.UnitaryDecomposition.DecA.kOp_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T17:28:20.491891+00:00
-- url     : https://prove2.me/theorems/539dd00e-6ec7-518d-96e5-64663da8010d
-- title:
--   Dec A: k Op apply
-- statement:
--   The Dec A construction uses the k Op apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/CasimirDecomposition/CasApply.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/CasimirDecomposition/CasApply.lean#L69-L71

import Definitions.hex_8c.hex_0e.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckermanGapSmall
import Definitions.hex_d6.hex_e1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_PoulsenSmoothVectorsDense
import Definitions.hex_a8.hex_aa.Def_Development_WeilBound_CoreStatements_BranchingTraces_CasimirDecomposition_CasApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace Classical
noncomputable section
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.DecA
open CompanionTheory.Zuck BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (IsHCParam)
open PI.ZuckTensor (GapAtLeast)
variable {t : ∀ n : ℕ, (Fin n → Bool) → ℝ} {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}

theorem PositivityTheory.UnitaryDecomposition.DecA.kOp_apply (U : URep k r) (x : M (vr k r true, U)) (c : Fin (2 * r + k + 1)) :
    kOp U x c = ∑ b, U.dC (Matrix.single c b 1) (x b) := by sorry
