-- Prove2me | Theorems.hex_c4.hex_cc.Thm_PositivityTheory_HtPt_Flagb_flagStep_top
-- name    : PositivityTheory.HtPt.Flagb.flagStep_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:24:57.759568+00:00
-- url     : https://prove2.me/theorems/c4cc2c45-e185-5982-930c-9cf02085d941
-- title:
--   Flagb: flag Step top
-- statement:
--   The Flagb construction uses the flag Step top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbAlg.lean#L149-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbAlg.lean#L149-L153

import Mathlib
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_cb.hex_30.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open GlobalTheory.CompanionTheory.Ar
variable {o Ω L : Type} [CommRing o] [Field Ω] [Algebra o Ω] {A : Subalgebra o Ω} [AddCommGroup L] [Module Ω L]

theorem PositivityTheory.HtPt.Flagb.flagStep_top {r : ℕ} (b : Fin r → L) : flagStep Ω b r = Submodule.span Ω (Set.range b) := by sorry
