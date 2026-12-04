-- Prove2me | Theorems.hex_c7.hex_b7.Thm_GlobalTheory_T_thickSet_density_le_inv_four_Lw
-- name    : GlobalTheory.T.thickSet_density_le_inv_four_Lw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:54:27.379076+00:00
-- url     : https://prove2.me/theorems/c7b7074a-3c36-4330-b523-98968fd70a76
-- title:
--   T: thick Set density le inv four Lw
-- statement:
--   The T construction uses the thick Set density le inv four Lw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThickSetDensityLeInvFourLwStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThickSetDensityLeInvFourLwStatement.lean#L7-L8

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickSetDensityLeInvFourLw
import Mathlib
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_fd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickSetDensityLeInvFourLwStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.thickSet_density_le_inv_four_Lw : ∀ (D : D7) (L : SizeData₂ D), 8 * D.host.Lw < D.R.n → L.de2 ≤ 1 / (4 * (D.host.Lw : ℝ)) := by sorry
