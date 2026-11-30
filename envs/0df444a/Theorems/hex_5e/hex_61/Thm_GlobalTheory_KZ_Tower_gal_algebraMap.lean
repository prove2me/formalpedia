-- Prove2me | Theorems.hex_5e.hex_61.Thm_GlobalTheory_KZ_Tower_gal_algebraMap
-- name    : GlobalTheory.KZ.Tower.gal_algebraMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:42:44.770576+00:00
-- url     : https://prove2.me/theorems/5e6129c4-671b-556e-b09b-6ce44f8754e5
-- title:
--   Tower: gal algebra Map
-- statement:
--   The Tower construction uses the gal algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OverAffineJLineComapSlGal.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OverAffineJLineComapSlGal.lean#L24-L30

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

theorem GlobalTheory.KZ.Tower.gal_algebraMap (X : Tower Ω ε) (s : Ω ≃ₐ[ℚ] Ω) (c : Ω) :
    X.gal s (algebraMap Ω X.K c) = algebraMap Ω X.K (s c) := by sorry
