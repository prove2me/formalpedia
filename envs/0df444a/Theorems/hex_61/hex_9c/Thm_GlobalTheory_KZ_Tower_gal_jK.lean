-- Prove2me | Theorems.hex_61.hex_9c.Thm_GlobalTheory_KZ_Tower_gal_jK
-- name    : GlobalTheory.KZ.Tower.gal_jK
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:42:49.316838+00:00
-- url     : https://prove2.me/theorems/619c3874-64bd-5326-aae8-336f3195513d
-- title:
--   Tower: gal j K
-- statement:
--   The Tower construction uses the gal j K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OverAffineJLineComapSlGal.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OverAffineJLineComapSlGal.lean#L32-L38

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_01.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralModularTowerJCompGlTwoPosRatStatement
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OverAffineJLineComapSlGal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.Tower.gal_jK (X : Tower Ω ε) (s : Ω ≃ₐ[ℚ] Ω) : X.gal s X.jK = X.jK := by sorry
