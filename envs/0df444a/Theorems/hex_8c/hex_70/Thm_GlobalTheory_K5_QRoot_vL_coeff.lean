-- Prove2me | Theorems.hex_8c.hex_70.Thm_GlobalTheory_K5_QRoot_vL_coeff
-- name    : GlobalTheory.K5.QRoot.vL_coeff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:44:27.30972+00:00
-- url     : https://prove2.me/theorems/8c70d24f-d384-4f69-82f0-66aff1cdf114
-- title:
--   QRoot: v L coeff
-- statement:
--   The QRoot construction uses the v L coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsReparametrizationByTowerParameter.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsReparametrizationByTowerParameter.lean#L25-L27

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

theorem GlobalTheory.K5.QRoot.vL_coeff (a : Lau p) (i : ℤ) : (vL p n a).coeff ((p : ℤ) ^ n * i) = a.coeff i := by sorry
