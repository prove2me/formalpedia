-- Prove2me | Theorems.hex_d9.hex_93.Thm_GlobalTheory_QLog_Chart_existsUnique_isLie
-- name    : GlobalTheory.QLog.Chart.existsUnique_isLie
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:43:45.303058+00:00
-- url     : https://prove2.me/theorems/d9939cc5-366b-5daa-ad1a-09bb0e615694
-- title:
--   Chart: exists Unique is Lie
-- statement:
--   The Chart construction uses the exists Unique is Lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsLie.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsLie.lean#L11-L31

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_01.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEvDefectDvd
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefectCompat
import Definitions.hex_35.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLieOfAdditive
import Definitions.hex_b3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory

theorem GlobalTheory.QLog.Chart.existsUnique_isLie : ∀ (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [CommRing E] [Algebra O E], IsFrame p E (RingHom.id O) → ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d), ∀ (f : MvPowerSeries (Fin d) E), QL c.μ ⊤ f → ∃! l : G.dual.Lie, c.IsLie f l := by sorry
