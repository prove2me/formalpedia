-- Prove2me | Theorems.hex_b2.hex_54.Thm_GlobalTheory_FockHol_EntryDiff_inv
-- name    : GlobalTheory.FockHol.EntryDiff.inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:33:47.008153+00:00
-- url     : https://prove2.me/theorems/b2546830-70af-5742-9f66-4928c8c94970
-- title:
--   Entry Diff: inv
-- statement:
--   The Entry Diff construction uses the inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockActionsIsHolomorphicProductKRepFamily.lean#L44-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockActionsIsHolomorphicProductKRepFamily.lean#L44-L54

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjointStatement
import Definitions.hex_d6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockActionsIsHolomorphicProductKRepFamily
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv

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

theorem GlobalTheory.FockHol.EntryDiff.inv {M : E → Matrix (Fin n) (Fin n) ℂ} (h : EntryDiff M z) (hu : IsUnit (M z)) :
    EntryDiff (fun w => (M w)⁻¹) z := by sorry
