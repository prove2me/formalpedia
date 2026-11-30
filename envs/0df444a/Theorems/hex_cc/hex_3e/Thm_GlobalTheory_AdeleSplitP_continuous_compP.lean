-- Prove2me | Theorems.hex_cc.hex_3e.Thm_GlobalTheory_AdeleSplitP_continuous_compP
-- name    : GlobalTheory.AdeleSplitP.continuous_compP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:16:40.471662+00:00
-- url     : https://prove2.me/theorems/cc3ef44e-c234-4c24-a934-1254cd5a6fe4
-- title:
--   Adele Split P: continuous comp P
-- statement:
--   The Adele Split P construction uses the continuous comp P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatFiniteAdelesSplitAwayFromPrimePadic.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatFiniteAdelesSplitAwayFromPrimePadic.lean#L43-L45

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_98.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatFiniteAdelesSplitAwayFromPrimePadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.AdeleSplitP
open GlobalTheory.LKTrip Rat.HeightOneSpectrum
attribute [local instance] GlobalTheory.AdeleSplitP._p2m_local_instance_a1390c31c6_11

theorem GlobalTheory.AdeleSplitP.continuous_compP (p : ℕ) [Fact p.Prime] : Continuous (compP p) := by sorry
