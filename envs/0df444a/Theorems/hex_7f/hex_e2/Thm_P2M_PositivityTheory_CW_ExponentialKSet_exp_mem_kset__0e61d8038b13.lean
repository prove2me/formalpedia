-- Prove2me | Theorems.hex_7f.hex_e2.Thm_P2M_PositivityTheory_CW_ExponentialKSet_exp_mem_kset__0e61d8038b13
-- name    : P2M_PositivityTheory_CW_ExponentialKSet_exp_mem_kset__0e61d8038b13
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:40.912487+00:00
-- url     : https://prove2.me/theorems/7fe2e422-9fce-5d59-b109-ac5f49d384ed
-- title:
--   P2 M Positivity Theory CW Exponential KSet exp mem kset  0e61d8038b13: P2 M Positivity Theory CW Exponential KSet exp mem kset  0e61d8038b13
-- statement:
--   The P2 M Positivity Theory CW Exponential KSet exp mem kset  0e61d8038b13 construction uses the P2 M Positivity Theory CW Exponential KSet exp mem kset  0e61d8038b13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/BilinearFormCasimir.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/BilinearFormCasimir.lean#L13-L23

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

theorem P2M_PositivityTheory_CW_ExponentialKSet_exp_mem_kset__0e61d8038b13 {ε : Fin n → Bool} {X : Mx n} (h1 : Xᴴ = -X) (h2 : Commute X (Formalism.REAL.Jm ε)) (t : ℝ) :
    NormedSpace.exp (t • X) ∈ Formalism.REAL.Kset ε := by sorry

alias «PositivityTheory».«CW».«ExponentialKSet».«exp_mem_kset'» := P2M_PositivityTheory_CW_ExponentialKSet_exp_mem_kset__0e61d8038b13
