-- Prove2me | Theorems.hex_bd.hex_72.Thm_P2M_PositivityTheory_CW_ExponentialKSet_single_neg__3f274e9fc131
-- name    : P2M_PositivityTheory_CW_ExponentialKSet_single_neg__3f274e9fc131
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:42.734169+00:00
-- url     : https://prove2.me/theorems/bd72b58e-b80b-5c08-8fda-a2a46719395f
-- title:
--   P2 M Positivity Theory CW Exponential KSet single neg  3f274e9fc131: P2 M Positivity Theory CW Exponential KSet single neg  3f274e9fc131
-- statement:
--   The P2 M Positivity Theory CW Exponential KSet single neg  3f274e9fc131 construction uses the P2 M Positivity Theory CW Exponential KSet single neg  3f274e9fc131 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/BilinearFormCasimir.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/BilinearFormCasimir.lean#L43-L46

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_94.hex_0b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_BilinearFormCasimir
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open ReciprocityTheory.ChartRestriction.DS (actM casimirK)
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.ExponentialKSet
variable {n : ℕ}

theorem P2M_PositivityTheory_CW_ExponentialKSet_single_neg__3f274e9fc131 (a b : Fin n) (c : ℂ) : Matrix.single a b (-c) = -Matrix.single a b c := by sorry

alias «PositivityTheory».«CW».«ExponentialKSet».«single_neg'» := P2M_PositivityTheory_CW_ExponentialKSet_single_neg__3f274e9fc131
