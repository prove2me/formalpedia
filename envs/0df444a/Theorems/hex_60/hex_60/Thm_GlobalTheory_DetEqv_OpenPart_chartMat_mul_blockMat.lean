-- Prove2me | Theorems.hex_60.hex_60.Thm_GlobalTheory_DetEqv_OpenPart_chartMat_mul_blockMat
-- name    : GlobalTheory.DetEqv.OpenPart.chartMat_mul_blockMat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:29:31.805128+00:00
-- url     : https://prove2.me/theorems/606050a6-7011-5681-818a-c40248d985cd
-- title:
--   Open Part: chart Mat mul block Mat
-- statement:
--   The Open Part construction uses the chart Mat mul block Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalUnique.lean#L280-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalUnique.lean#L280-L287

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSBEventuallySliceEq
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_3b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.OpenPart
open Set Filter Topology Matrix MeasureTheory GlobalTheory.SplitWeil ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n m : ℕ} {Y : Type} [TopologicalSpace Y]

theorem GlobalTheory.DetEqv.OpenPart.chartMat_mul_blockMat {K : Type} [CommRing K] (u : Fin m → K) (s : K) (a : Fin n → K)
    (R : Matrix (Fin n) (Fin m) K) (c : Fin m → K) (g : Matrix (Fin m) (Fin m) K) :
    chartMat u s a R * blockMat c g = chartMat (c + u ᵥ* g) s a (R * g) := by sorry
