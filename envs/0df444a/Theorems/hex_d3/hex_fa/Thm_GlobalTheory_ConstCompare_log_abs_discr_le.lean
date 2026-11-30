-- Prove2me | Theorems.hex_d3.hex_fa.Thm_GlobalTheory_ConstCompare_log_abs_discr_le
-- name    : GlobalTheory.ConstCompare.log_abs_discr_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:34:10.894573+00:00
-- url     : https://prove2.me/theorems/d3fa286a-217b-5419-963b-777378052e33
-- title:
--   Const Compare: log abs discr le
-- statement:
--   The Const Compare construction uses the log abs discr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L168-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L168-L179

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstCompare
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7}

theorem GlobalTheory.ConstCompare.log_abs_discr_le (L : SizeData₂ D) {C : ℝ} (hC : 1 ≤ C)
    (h : logdE D / (2 * (D.R.f : ℝ)) + |L.logDerivativeAtOne| ≤ 2 * L.sc.L) :
    Real.log |((discr D.host.E : ℤ) : ℝ)| ≤ C * ((D.R.f : ℝ) * D.R.r * L.sc.L) := by sorry
