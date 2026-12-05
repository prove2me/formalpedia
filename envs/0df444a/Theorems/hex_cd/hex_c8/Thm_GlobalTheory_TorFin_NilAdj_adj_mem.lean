-- Prove2me | Theorems.hex_cd.hex_c8.Thm_GlobalTheory_TorFin_NilAdj_adj_mem
-- name    : GlobalTheory.TorFin.NilAdj.adj_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:15:51.587226+00:00
-- url     : https://prove2.me/theorems/cdc83d7d-1bf1-59f0-9174-ffeb8fd10fae
-- title:
--   Nil Adj: adj mem
-- statement:
--   The Nil Adj construction uses the adj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilradicalAdjointExpStable.lean#L43-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilradicalAdjointExpStable.lean#L43-L66

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_a9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilradicalAdjointExpStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.NilAdj

theorem GlobalTheory.TorFin.NilAdj.adj_mem {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ} (hJ : Jᴴ = J) (hdet : IsUnit J.det) {x : Fin n → ℂ}
    {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y ∈ nilRad J x) : J⁻¹ * Yᴴ * J ∈ nilRad J x := by sorry
