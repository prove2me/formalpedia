-- Prove2me | Theorems.hex_51.hex_30.Thm_GlobalTheory_PsCo_PcEF_modeMatrixDet_eq_adjointDet
-- name    : GlobalTheory.PsCo.PcEF.modeMatrixDet_eq_adjointDet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:46:34.219481+00:00
-- url     : https://prove2.me/theorems/51304da4-2592-5a7f-95e0-85029be639a7
-- title:
--   Pc EF: mode Matrix Det eq adjoint Det
-- statement:
--   The Pc EF construction uses the mode Matrix Det eq adjoint Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModeMatrixDetEqAdjointDet.lean#L99-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModeMatrixDetEqAdjointDet.lean#L99-L113

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_93.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModeMatrixDetEqAdjointDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Matrix
open GlobalTheory.PsCo.Pc1 (Mat Poly ev OmP Mode dM dZ barM sg)
open ReciprocityTheory.ChartRestriction.DS.TRGap (physDet IsPhys)
open GlobalTheory.PsCo.PcEF
open OmegaDeterminant

theorem GlobalTheory.PsCo.PcEF.modeMatrixDet_eq_adjointDet : OmDet := by sorry
