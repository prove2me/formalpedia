-- Prove2me | Theorems.hex_6e.hex_1a.Thm_GlobalTheory_KZ_JInt_mob_im
-- name    : GlobalTheory.KZ.JInt.mob_im
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:26:25.137577+00:00
-- url     : https://prove2.me/theorems/6e1a3a75-5442-4593-b550-3581f8713cc9
-- title:
--   JInt: mob im
-- statement:
--   The JInt construction uses the mob im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralModularTowerJCompGlTwoPosRat.lean#L34-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralModularTowerJCompGlTwoPosRat.lean#L34-L49

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralModularTowerJCompGlTwoPosRat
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
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.JInt
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.JInt.mob_im (g : GQ) {z : ℂ} (hz : z ∈ Hs) : mob g z ∈ Hs := by sorry
