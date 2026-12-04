-- Prove2me | Theorems.hex_a4.hex_e4.Thm_P2M_GlobalTheory_LogDR_ChartMem__Multi_orderEmbOfFin_27ed5374feb9
-- name    : P2M_GlobalTheory_LogDR_ChartMem__Multi_orderEmbOfFin_27ed5374feb9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:50:58.373488+00:00
-- url     : https://prove2.me/theorems/a4e42c9e-60f6-5a3d-8454-114d91e564e4
-- title:
--   P2 M Global Theory Log DR Chart Mem  Multi order Emb Of Fin 27ed5374feb9: P2 M Global Theory Log DR Chart Mem  Multi order Emb Of Fin 27ed5374feb9
-- statement:
--   The P2 M Global Theory Log DR Chart Mem  Multi order Emb Of Fin 27ed5374feb9 construction uses the P2 M Global Theory Log DR Chart Mem  Multi order Emb Of Fin 27ed5374feb9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemChartFormsIff.lean#L72-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemChartFormsIff.lean#L72-L80

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_30.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDifferentialMulLogCoordinateWedgeStatement
import Definitions.hex_33.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemChartFormsIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR GlobalTheory.LogDR.ChartMem
variable {K : Type} [Field K]

theorem P2M_GlobalTheory_LogDR_ChartMem__Multi_orderEmbOfFin_27ed5374feb9 {n a : ℕ} (x : Fin n → Kˣ) (J I : Finset (Fin n)) (h : I.card = a) :
    ExteriorAlgebra.ιMulti K a (fun i => frame x J (I.orderEmbOfFin h i)) =
      (∏ j ∈ I \ J, (x j : K)) • logWedge x I := by sorry

alias «GlobalTheory».«LogDR».«ChartMem».«ιMulti_orderEmbOfFin» := P2M_GlobalTheory_LogDR_ChartMem__Multi_orderEmbOfFin_27ed5374feb9
