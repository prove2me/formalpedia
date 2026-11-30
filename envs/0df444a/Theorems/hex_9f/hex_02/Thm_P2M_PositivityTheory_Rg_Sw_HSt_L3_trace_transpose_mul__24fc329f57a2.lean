-- Prove2me | Theorems.hex_9f.hex_02.Thm_P2M_PositivityTheory_Rg_Sw_HSt_L3_trace_transpose_mul__24fc329f57a2
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_L3_trace_transpose_mul__24fc329f57a2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:57:06.599307+00:00
-- url     : https://prove2.me/theorems/9f02914b-872e-47d5-bc13-ea7a516d8afc
-- title:
--   P2 M Positivity Theory Rg Sw HSt L3 trace transpose mul  24fc329f57a2: P2 M Positivity Theory Rg Sw HSt L3 trace transpose mul  24fc329f57a2
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt L3 trace transpose mul  24fc329f57a2 construction uses the P2 M Positivity Theory Rg Sw HSt L3 trace transpose mul  24fc329f57a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/TraceTransposeMul.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/TraceTransposeMul.lean#L32-L33

import Mathlib
import Definitions.hex_32.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_MultiplicityOneTestOperatorsAlt
import Definitions.hex_34.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_HermTranspose
import Definitions.hex_d8.hex_a1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ContinuousGramX
import Definitions.hex_b0.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_GaussM
import Definitions.hex_04.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ContinuousEvXI
import Definitions.hex_db.hex_cc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_TraceTransposeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.L3
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR.G
variable {m n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_HSt_L3_trace_transpose_mul__24fc329f57a2 (X Y : Matrix (Fin n) (Fin n) ℂ) : (Xᵀ * Y).trace = (Yᵀ * X).trace := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«L3».«trace_transpose_mul'» := P2M_PositivityTheory_Rg_Sw_HSt_L3_trace_transpose_mul__24fc329f57a2
