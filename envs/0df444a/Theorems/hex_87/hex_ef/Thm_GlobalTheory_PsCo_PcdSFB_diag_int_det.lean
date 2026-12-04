-- Prove2me | Theorems.hex_87.hex_ef.Thm_GlobalTheory_PsCo_PcdSFB_diag_int_det
-- name    : GlobalTheory.PsCo.PcdSFB.diag_int_det
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:47:57.158117+00:00
-- url     : https://prove2.me/theorems/87ef7258-aba5-5a38-8c2c-ca6f5cd6c80c
-- title:
--   Pcd SFB: diag int det
-- statement:
--   The Pcd SFB construction uses the diag int det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivScale.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivScale.lean#L28-L31

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_9c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdSFB

theorem GlobalTheory.PsCo.PcdSFB.diag_int_det {ι : Type} [Fintype ι] (d : ι → ℂ) :
    LinearMap.det ((diag_int_map d).restrictScalars ℝ) = ∏ x, ‖d x‖ ^ 2 := by sorry
