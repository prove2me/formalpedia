-- Prove2me | Theorems.hex_a1.hex_75.Thm_PositivityTheory_CW_CasimirNonnegativeSymmetric_re_inner_casK_nonneg
-- name    : PositivityTheory.CW.CasimirNonnegativeSymmetric.re_inner_casK_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:57:54.372575+00:00
-- url     : https://prove2.me/theorems/a175d70d-143d-5d8d-aa83-1f30acabc885
-- title:
--   Casimir Nonnegative Symmetric: re inner cas K nonneg
-- statement:
--   The Casimir Nonnegative Symmetric construction uses the re inner cas K nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/MatrixActionLinear.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/MatrixActionLinear.lean#L19-L27

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_31.hex_3e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_MatrixActionLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.DS (casimirK IsGlRep IsInfUnitary IsKStableSub adjSign)
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.CasimirNonnegativeSymmetric
variable {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {E : Fin n → Fin n → Module.End ℂ V}

theorem PositivityTheory.CW.CasimirNonnegativeSymmetric.re_inner_casK_nonneg (hU : IsInfUnitary ε E) (x : V) : 0 ≤ (⟪x, casimirK ε E x⟫_ℂ).re := by sorry
