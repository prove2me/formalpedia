-- Prove2me | Theorems.hex_4a.hex_4b.Thm_PositivityTheory_CW_HighestWeightKernel_inner_casimirK
-- name    : PositivityTheory.CW.HighestWeightKernel.inner_casimirK
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:59:18.41912+00:00
-- url     : https://prove2.me/theorems/4a4bee41-b550-53d3-9fdc-a7a5c4ff38a5
-- title:
--   Highest Weight Kernel: inner casimir K
-- statement:
--   The Highest Weight Kernel construction uses the inner casimir K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/KTypesFiniteOfHighestWeight.lean#L45-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/KTypesFiniteOfHighestWeight.lean#L45-L56

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_1e.hex_5a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_KTypesFiniteOfHighestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS (casimirK IsGlRep IsInfUnitary IsKHWVec IsKStableSub adjSign)
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.HighestWeightKernel
variable {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {E : Fin n → Fin n → Module.End ℂ V}

theorem PositivityTheory.CW.HighestWeightKernel.inner_casimirK (hU : IsInfUnitary ε E) (w : V) :
    ⟪w, casimirK ε E w⟫_ℂ =
      ((∑ a, ∑ b ∈ Finset.univ.filter (fun b => ε b = ε a), ‖E b a w‖ ^ 2 : ℝ) : ℂ) := by sorry
