-- Prove2me | Theorems.hex_c5.hex_11.Thm_GlobalTheory_AfPCpctDen_exists_nat_adele
-- name    : GlobalTheory.AfPCpctDen.exists_nat_adele
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:47:17.241225+00:00
-- url     : https://prove2.me/theorems/c511852e-7ac4-5664-b63a-87bf56194097
-- title:
--   Af PCpct Den: exists nat adele
-- statement:
--   The Af PCpct Den construction uses the exists nat adele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonPosDenominatorOfIsCompactFiniteAdele.lean#L36-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonPosDenominatorOfIsCompactFiniteAdele.lean#L36-L50

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_e4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonPosDenominatorOfIsCompactFiniteAdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum GlobalTheory.LKTrip GlobalTheory.LKMid
open scoped TensorProduct Classical RestrictedProduct
open GlobalTheory GlobalTheory.AfPCpctDen

theorem GlobalTheory.AfPCpctDen.exists_nat_adele {p : ℕ} (a : AfP p) :
    ∃ n : ℕ, 0 < n ∧ (n : AfP p) * a ∈ LevelExists.intAfP p := by sorry
