-- Prove2me | Theorems.hex_50.hex_d5.Thm_GlobalTheory_Count_Cartan_dOp_mul_le
-- name    : GlobalTheory.Count.Cartan.dOp_mul_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:27:54.517141+00:00
-- url     : https://prove2.me/theorems/50d5180e-cc56-48c7-9e91-dc21b08bfb1a
-- title:
--   Cartan: d Op mul le
-- statement:
--   The Cartan construction uses the d Op mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPosOfIsUnit.lean#L329-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPosOfIsUnit.lean#L329-L333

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

theorem GlobalTheory.Count.Cartan.dOp_mul_le (hn : 1 ≤ n) {g g' : Matrix (Fin n) (Fin n) ℂ} (hg : IsUnit g) (hg' : IsUnit g') :
    dOp (g * g') ≤ dOp g + dOp g' := by sorry
