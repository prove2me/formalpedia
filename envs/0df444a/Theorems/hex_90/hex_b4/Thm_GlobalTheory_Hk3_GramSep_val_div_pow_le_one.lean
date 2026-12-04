-- Prove2me | Theorems.hex_90.hex_b4.Thm_GlobalTheory_Hk3_GramSep_val_div_pow_le_one
-- name    : GlobalTheory.Hk3.GramSep.val_div_pow_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:53:22.998246+00:00
-- url     : https://prove2.me/theorems/90b4c4d7-3d9a-5685-8811-ce3ee9b9af3f
-- title:
--   Gram Sep: val div pow le one
-- statement:
--   The Gram Sep construction uses the val div pow le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralGramCorrectionSkewHermitianMaximal.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralGramCorrectionSkewHermitianMaximal.lean#L23-L30

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_6f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGramCorrectionSkewHermitianMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.GramSep
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.GramSep.val_div_pow_le_one {ϖ x y : L} {k m : ℕ} (hϖ : Valued.v ϖ ≤ 1) (hy : Valued.v y = Valued.v ϖ) (hϖ0 : ϖ ≠ 0)
    (hx : Valued.v x ≤ Valued.v ϖ ^ m) (hkm : k ≤ m) : x * (y ^ k)⁻¹ ∈ Formalism.UG.intL L := by sorry
