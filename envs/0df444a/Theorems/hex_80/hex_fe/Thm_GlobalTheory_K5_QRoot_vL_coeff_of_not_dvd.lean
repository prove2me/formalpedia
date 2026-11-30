-- Prove2me | Theorems.hex_80.hex_fe.Thm_GlobalTheory_K5_QRoot_vL_coeff_of_not_dvd
-- name    : GlobalTheory.K5.QRoot.vL_coeff_of_not_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:44:50.688004+00:00
-- url     : https://prove2.me/theorems/80fe3c72-4097-446a-a85c-7bed9a63e116
-- title:
--   QRoot: v L coeff of not dvd
-- statement:
--   The QRoot construction uses the v L coeff of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsReparametrizationByTowerParameter.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsReparametrizationByTowerParameter.lean#L29-L32

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.QRoot
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)

theorem GlobalTheory.K5.QRoot.vL_coeff_of_not_dvd (a : Lau p) (r : ℤ) (h : ¬ (p : ℤ) ^ n ∣ r) : (vL p n a).coeff r = 0 := by sorry
