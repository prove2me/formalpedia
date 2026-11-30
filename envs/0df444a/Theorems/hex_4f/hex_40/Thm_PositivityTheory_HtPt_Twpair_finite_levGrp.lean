-- Prove2me | Theorems.hex_4f.hex_40.Thm_PositivityTheory_HtPt_Twpair_finite_levGrp
-- name    : PositivityTheory.HtPt.Twpair.finite_levGrp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:49:28.691371+00:00
-- url     : https://prove2.me/theorems/4f409a15-8423-5cf1-a06b-0f94ceaed9c7
-- title:
--   Twpair: finite lev Grp
-- statement:
--   The Twpair construction uses the finite lev Grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpairAlg.lean#L208-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpairAlg.lean#L208-L216

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Definitions.hex_f2.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpair
variable {La : Type} [AddCommGroup La]

theorem PositivityTheory.HtPt.Twpair.finite_levGrp [Module.Finite ℤ La] {p : ℕ} (hp : p ≠ 0) (n : ℕ) : Finite (LevGrp La p n) := by sorry
