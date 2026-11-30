-- Prove2me | Theorems.hex_4f.hex_2b.Thm_PositivityTheory_HtPt_Flagb_one_mem_of_max
-- name    : PositivityTheory.HtPt.Flagb.one_mem_of_max
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:25:40.619849+00:00
-- url     : https://prove2.me/theorems/4f2b49f6-2c53-4208-9d90-15a0964b1c94
-- title:
--   Flagb: one mem of max
-- statement:
--   The Flagb construction uses the one mem of max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbAlg.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbAlg.lean#L15-L19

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
variable {A Ω W : Type} [CommRing A] [Field Ω] [Algebra A Ω] [AddCommGroup W] [Module Ω W] [Module A W]
  [IsScalarTower A Ω W]

theorem PositivityTheory.HtPt.Flagb.one_mem_of_max (I : Ideal A) (h : ∀ m : Ideal A, m.IsMaximal → ∃ s ∈ I, s ∉ m) : (1 : A) ∈ I := by sorry
