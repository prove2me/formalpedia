-- Prove2me | Theorems.hex_5f.hex_94.Thm_PositivityTheory_HtPt_Flagb_map_smul_alg
-- name    : PositivityTheory.HtPt.Flagb.map_smul_alg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:34:17.878815+00:00
-- url     : https://prove2.me/theorems/5f948f94-7a90-47d3-8e2a-a483c449a2d7
-- title:
--   Flagb: map smul alg
-- statement:
--   The Flagb construction uses the map smul alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbAlg.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbAlg.lean#L21-L22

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

theorem PositivityTheory.HtPt.Flagb.map_smul_alg (φ : W →ₗ[Ω] Ω) (a : A) (w : W) : φ (a • w) = algebraMap A Ω a * φ w := by sorry
