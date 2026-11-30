-- Prove2me | Theorems.hex_61.hex_e4.Thm_GlobalTheory_PathVar_hs_smul_le
-- name    : GlobalTheory.PathVar.hs_smul_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:15:19.786016+00:00
-- url     : https://prove2.me/theorems/61e41e51-218c-5611-800d-097aafc940ac
-- title:
--   Path Var: hs smul le
-- statement:
--   The Path Var construction uses the hs smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RepresentativeValuesVectorVariationUnipotentOrbi.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RepresentativeValuesVectorVariationUnipotentOrbi.lean#L62-L67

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

theorem GlobalTheory.PathVar.hs_smul_le {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Formalism.REAL.hs (s • X) ≤ Formalism.REAL.hs X := by sorry
