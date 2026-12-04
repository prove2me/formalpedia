-- Prove2me | Theorems.hex_ab.hex_c9.Thm_GlobalTheory_FockHol_EntryDiff_affine
-- name    : GlobalTheory.FockHol.EntryDiff.affine
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:49:22.685891+00:00
-- url     : https://prove2.me/theorems/abc94627-ab4f-5ac6-8a9e-4fb7d8f2a02e
-- title:
--   Entry Diff: affine
-- statement:
--   The Entry Diff construction uses the affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockActionsIsHolomorphicProductKRepFamily.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockActionsIsHolomorphicProductKRepFamily.lean#L38-L42

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjointStatement
import Definitions.hex_d6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockActionsIsHolomorphicProductKRepFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockHol
open Matrix
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E} {n : ℕ}

theorem GlobalTheory.FockHol.EntryDiff.affine {M : E → Matrix (Fin n) (Fin n) ℂ} (h : EntryDiff M z) (A B : Matrix (Fin n) (Fin n) ℂ) :
    EntryDiff (fun w => A * M w + B) z := by sorry
