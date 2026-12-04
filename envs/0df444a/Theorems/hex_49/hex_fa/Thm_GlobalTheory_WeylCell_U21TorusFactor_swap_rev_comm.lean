-- Prove2me | Theorems.hex_49.hex_fa.Thm_GlobalTheory_WeylCell_U21TorusFactor_swap_rev_comm
-- name    : GlobalTheory.WeylCell.U21TorusFactor.swap_rev_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:54:08.73135+00:00
-- url     : https://prove2.me/theorems/49fa2060-39e4-57dc-85cf-c70260883a4d
-- title:
--   U21 Torus Factor: swap rev comm
-- statement:
--   The U21 Torus Factor construction uses the swap rev comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryRankOneSphericalIntegrandDiagonalTorusFac.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryRankOneSphericalIntegrandDiagonalTorusFac.lean#L11-L19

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

theorem GlobalTheory.WeylCell.U21TorusFactor.swap_rev_comm {n : ℕ} (a i : Fin n) :
    Equiv.swap a a.rev i.rev = (Equiv.swap a a.rev i).rev := by sorry
