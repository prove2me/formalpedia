-- Prove2me | Theorems.hex_cc.hex_d0.Thm_GlobalTheory_WeylCell_U21TorusFactor_ordL_inv
-- name    : GlobalTheory.WeylCell.U21TorusFactor.ordL_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:31:01.740407+00:00
-- url     : https://prove2.me/theorems/ccd0a79b-ddf9-5e51-8b29-be4c0ddd96a9
-- title:
--   U21 Torus Factor: ord L inv
-- statement:
--   The U21 Torus Factor construction uses the ord L inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryRankOneSphericalIntegrandDiagonalTorusFac.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryRankOneSphericalIntegrandDiagonalTorusFac.lean#L47-L52

import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_87.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRankOneSphericalIntegrandDiagonalTorusFac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
noncomputable section
open GlobalTheory GlobalTheory.WeylCell GlobalTheory.WeylCell.U21TorusFactor
open Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.WeylCell.U21TorusFactor.ordL_inv (z : L) : ordL z⁻¹ = -ordL z := by sorry
