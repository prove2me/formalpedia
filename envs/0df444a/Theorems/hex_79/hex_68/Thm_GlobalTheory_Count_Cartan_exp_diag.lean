-- Prove2me | Theorems.hex_79.hex_68.Thm_GlobalTheory_Count_Cartan_exp_diag
-- name    : GlobalTheory.Count.Cartan.exp_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:24:19.843024+00:00
-- url     : https://prove2.me/theorems/7968791b-345a-5503-9d0f-9456923f82ec
-- title:
--   Cartan: exp diag
-- statement:
--   The Cartan construction uses the exp diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPosOfIsUnit.lean#L47-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPosOfIsUnit.lean#L47-L57

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Cartan
variable {n : ℕ}

theorem GlobalTheory.Count.Cartan.exp_diag {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (d : Fin n → ℝ) :
    NormedSpace.exp (U * diagonal (fun i => (d i : ℂ)) * Uᴴ) =
      U * diagonal (fun i => ((Real.exp (d i) : ℝ) : ℂ)) * Uᴴ := by sorry
