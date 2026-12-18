-- Prove2me | Theorems.hex_c4.hex_bb.Thm_GlobalTheory_LowDat_Quot_free_quot
-- name    : GlobalTheory.LowDat.Quot.free_quot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T23:44:16.993569+00:00
-- url     : https://prove2.me/theorems/c4bb49e3-cdac-5648-9cac-8c2e9319ef5c
-- title:
--   Quot: free quot
-- statement:
--   The Quot construction uses the free quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLowerDatumOfIsotropicSaturated.lean#L140-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLowerDatumOfIsotropicSaturated.lean#L140-L146

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntEqFinrankRingOfIntegersMul
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_1d.hex_a7.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_PEqQOfNeg
import Definitions.hex_ed.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerDatumOfIsotropicSaturated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
open GlobalTheory GlobalTheory.LowDat GlobalTheory.LowDat.Quot

theorem GlobalTheory.LowDat.Quot.free_quot {L : Type} [AddCommGroup L] [Module.Finite ℤ L] (N : Submodule ℤ L)
    (h : ∀ (n : ℕ) (x : L), n ≠ 0 → n • x ∈ N → x ∈ N) : Module.Free ℤ (L ⧸ N) := by sorry
