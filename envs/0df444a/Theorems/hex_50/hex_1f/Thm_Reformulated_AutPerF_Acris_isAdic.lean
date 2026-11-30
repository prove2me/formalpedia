-- Prove2me | Theorems.hex_50.hex_1f.Thm_Reformulated_AutPerF_Acris_isAdic
-- name    : Reformulated.AutPerF.Acris.isAdic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:44.305068+00:00
-- url     : https://prove2.me/theorems/501f4a6f-672c-58da-85dc-21e3dd8de846
-- title:
--   Acris: is Adic
-- statement:
--   The Acris construction uses the is Adic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Topology.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Topology.lean#L24-L24

import Mathlib
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_b5.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Topology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u v
variable (p : ℕ) [Fact p.Prime]
variable (R : Type u) [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

theorem Reformulated.AutPerF.Acris.isAdic : IsAdic (span {(p : Acris p R)}) := by sorry
