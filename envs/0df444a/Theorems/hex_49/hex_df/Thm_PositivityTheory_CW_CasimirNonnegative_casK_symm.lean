-- Prove2me | Theorems.hex_49.hex_df.Thm_PositivityTheory_CW_CasimirNonnegative_casK_symm
-- name    : PositivityTheory.CW.CasimirNonnegative.casK_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:53:07.355078+00:00
-- url     : https://prove2.me/theorems/49df9a7f-1c25-5205-8afa-f0eb7688305b
-- title:
--   Casimir Nonnegative: cas K symm
-- statement:
--   The Casimir Nonnegative construction uses the cas K symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/MatrixActionAdditive.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/MatrixActionAdditive.lean#L11-L18

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_16.hex_2e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_MatrixActionAdditive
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
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.CasimirNonnegative
variable {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {E : Fin n → Fin n → Module.End ℂ V}

theorem PositivityTheory.CW.CasimirNonnegative.casK_symm (hU : IsInfUnitary ε E) (x y : V) :
    ⟪casimirK ε E x, y⟫_ℂ = ⟪x, casimirK ε E y⟫_ℂ := by sorry
