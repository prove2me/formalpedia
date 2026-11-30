-- Prove2me | Theorems.hex_53.hex_90.Thm_PositivityTheory_HtPt_Gf_abel_sum
-- name    : PositivityTheory.HtPt.Gf.abel_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:23:47.777845+00:00
-- url     : https://prove2.me/theorems/5390eb10-d175-468c-a852-68a87629146f
-- title:
--   Gf: abel sum
-- statement:
--   The Gf construction uses the abel sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsMinorNeZero.lean#L82-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsMinorNeZero.lean#L82-L124

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_7b.hex_f1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsMinorNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gf

theorem PositivityTheory.HtPt.Gf.abel_sum : ∀ (N : ℕ) (lam x : Fin N → ℝ), (∀ i j, i ≤ j → lam j ≤ lam i) → (∀ i : ℕ, i ≤ N → 0 ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin N => (l : ℕ) < i), x l) → ∑ l, x l = 0 → 0 ≤ ∑ l, lam l * x l := by sorry
