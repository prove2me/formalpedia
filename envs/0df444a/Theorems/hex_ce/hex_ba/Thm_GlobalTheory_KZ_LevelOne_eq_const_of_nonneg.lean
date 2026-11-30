-- Prove2me | Theorems.hex_ce.hex_ba.Thm_GlobalTheory_KZ_LevelOne_eq_const_of_nonneg
-- name    : GlobalTheory.KZ.LevelOne.eq_const_of_nonneg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:09:06.23865+00:00
-- url     : https://prove2.me/theorems/cebae2f9-2316-5eb2-ad59-1640feb4708d
-- title:
--   Level One: eq const of nonneg
-- statement:
--   The Level One construction uses the eq const of nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlTwoInvariantHolomorphicMemAdjoinJInvariant.lean#L18-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlTwoInvariantHolomorphicMemAdjoinJInvariant.lean#L18-L69

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Definitions.hex_14.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExponentsIntegralOfTranslationInvariantStatement
import Definitions.hex_5e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerFunctionSlTwoIntInvariantStatement
import Definitions.hex_67.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerFunctionTendstoConstTermExponentialStatement
import Definitions.hex_54.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstOfSlTwoIntInvariantBoundedUpperHalfPlaneStatement
import Definitions.hex_5a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesPowOfLeadingQInvStatement
import Definitions.hex_42.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.LevelOne
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.LevelOne.eq_const_of_nonneg [IsAlgClosure ℚ Ω] (X : Tower Ω ε) (h : X.K) (hinv : ∀ γ : SL(2, ℤ), X.sl (ofSL γ) h = h)
    (φ : ℂ → ℂ) (hd : DifferentiableOn ℂ φ Hs) (ha : X.an h = (φ : Mero))
    (hneg : ∀ r : ℚ, r < 0 → (X.exp h).coeff r = 0) :
    h = algebraMap Ω X.K ((X.exp h).coeff 0) := by sorry
