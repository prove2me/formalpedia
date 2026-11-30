-- Prove2me | Theorems.hex_73.hex_ec.Thm_GlobalTheory_PMonE_rowT_eq_rowS
-- name    : GlobalTheory.PMonE.rowT_eq_rowS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T18:39:51.463166+00:00
-- url     : https://prove2.me/theorems/73ec64c8-e3c0-4039-97a9-8840509a5e5b
-- title:
--   PMon E: row T eq row S
-- statement:
--   The PMon E construction uses the row T eq row S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RowTEqRowS.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RowTEqRowS.lean#L22-L23

import Mathlib
import Definitions.hex_9c.hex_08.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MooreNorm
import Definitions.hex_94.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowTEqRowS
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
open Finset
variable {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [CharP F p] [PerfectRing F p]

theorem GlobalTheory.PMonE.rowT_eq_rowS {h : ℕ} (ϖ : F) (lam : Fin h → F) (K : ℕ) (x : Fin h → F) (r : Fin h) :
    rowT p ϖ lam K x r = rowS p ϖ lam K K x r := by sorry
