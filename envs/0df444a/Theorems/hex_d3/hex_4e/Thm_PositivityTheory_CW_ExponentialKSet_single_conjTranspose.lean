-- Prove2me | Theorems.hex_d3.hex_4e.Thm_PositivityTheory_CW_ExponentialKSet_single_conjTranspose
-- name    : PositivityTheory.CW.ExponentialKSet.single_conjTranspose
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:59:35.902792+00:00
-- url     : https://prove2.me/theorems/d34ea72f-251b-5db4-8e10-5b529647af46
-- title:
--   Exponential KSet: single conj Transpose
-- statement:
--   The Exponential KSet construction uses the single conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/BilinearFormCasimir.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/BilinearFormCasimir.lean#L38-L41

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

theorem PositivityTheory.CW.ExponentialKSet.single_conjTranspose (a b : Fin n) (c : ℂ) : (Matrix.single a b c)ᴴ = Matrix.single b a (star c) := by sorry
