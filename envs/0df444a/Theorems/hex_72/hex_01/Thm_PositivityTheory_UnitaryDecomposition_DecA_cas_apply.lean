-- Prove2me | Theorems.hex_72.hex_01.Thm_PositivityTheory_UnitaryDecomposition_DecA_cas_apply
-- name    : PositivityTheory.UnitaryDecomposition.DecA.cas_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T17:28:21.815731+00:00
-- url     : https://prove2.me/theorems/720134f2-2471-51a7-bc3e-7d57b98e8d69
-- title:
--   Dec A: cas apply
-- statement:
--   The Dec A construction uses the cas apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/CasimirDecomposition/CasApply.lean#L84-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/CasimirDecomposition/CasApply.lean#L84-L96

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

theorem PositivityTheory.UnitaryDecomposition.DecA.cas_apply (U : URep k r) (x : M (vr k r true, U)) (c : Fin (2 * r + k + 1)) :
    cas (vr k r true, U) x c = casR (vr k r true, U) x c - (2 : ℂ) • kOp U x c + ((2 * r + k + 1 : ℕ) : ℂ) • x c := by sorry
