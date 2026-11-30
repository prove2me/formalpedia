-- Prove2me | Theorems.hex_6a.hex_4d.Thm_P2M_GlobalTheory_PathVar_uMat_mul__0057729915f4
-- name    : P2M_GlobalTheory_PathVar_uMat_mul__0057729915f4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:13:01.802305+00:00
-- url     : https://prove2.me/theorems/6a4d5ddb-7648-56df-bb94-41412b177670
-- title:
--   P2 M Global Theory Path Var u Mat mul  0057729915f4: P2 M Global Theory Path Var u Mat mul  0057729915f4
-- statement:
--   The P2 M Global Theory Path Var u Mat mul  0057729915f4 construction uses the P2 M Global Theory Path Var u Mat mul  0057729915f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RepresentativeValuesVectorVariationUnipotentOrbi.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RepresentativeValuesVectorVariationUnipotentOrbi.lean#L12-L12

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_20.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RepresentativeValuesVectorVariationUnipotentOrbi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.PathVar

theorem P2M_GlobalTheory_PathVar_uMat_mul__0057729915f4 {n : ℕ} {ε : Fin n → Bool} (a b : Formalism.REAL.UJ ε) : uMat (a * b) = uMat a * uMat b := by sorry

alias «GlobalTheory».«PathVar».«uMat_mul'» := P2M_GlobalTheory_PathVar_uMat_mul__0057729915f4
