-- Prove2me | Theorems.hex_6e.hex_2a.Thm_GlobalTheory_Poinc_VSys_tate_nontrivial
-- name    : GlobalTheory.Poinc.VSys.tate_nontrivial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T17:05:06.664129+00:00
-- url     : https://prove2.me/theorems/6e2a9ab5-0285-5e8e-8ba7-c90560708a40
-- title:
--   VSys: tate nontrivial
-- statement:
--   The VSys construction uses the tate nontrivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateNontrivial.lean#L123-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateNontrivial.lean#L123-L124

import Mathlib
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrdGeOfForall
import Definitions.hex_0e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing GlobalTheory.PolFan GlobalTheory.LocM
open GlobalTheory GlobalTheory.Poinc

theorem GlobalTheory.Poinc.VSys.tate_nontrivial : ∀ y, VSys.tate.m y = 1 ∧ ∀ i, VSys.tate.t y i = PowerSeries.X ∧ VSys.tate.t y i ≠ 0 := by sorry
