-- Prove2me | Theorems.hex_66.hex_e1.Thm_GlobalTheory_PMonE_moore_step_eq_prod
-- name    : GlobalTheory.PMonE.moore_step_eq_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T18:39:38.816121+00:00
-- url     : https://prove2.me/theorems/66e1c303-c015-4f09-bf46-3f073054fce2
-- title:
--   PMon E: moore step eq prod
-- statement:
--   The PMon E construction uses the moore step eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MoorePowSubSelfEqProd.lean#L34-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MoorePowSubSelfEqProd.lean#L34-L49

import Mathlib
import Definitions.hex_9c.hex_08.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MooreNorm
import Definitions.hex_3f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MoorePowSubSelfEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PMonE
open Finset Polynomial

theorem GlobalTheory.PMonE.moore_step_eq_prod {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (x t : F) :
    x ^ p - t ^ (p - 1) * x = ∏ c : ZMod p, (x - ((c.val : ℕ) : F) * t) := by sorry
