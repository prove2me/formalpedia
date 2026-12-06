-- Prove2me | Theorems.hex_85.hex_eb.Thm_GlobalTheory_NormSignEven_conj_ne
-- name    : GlobalTheory.NormSignEven.conj_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:35.803539+00:00
-- url     : https://prove2.me/theorems/85eb024f-4ea6-5c87-abeb-42b0d77a1ab1
-- title:
--   Norm Sign Even: conj ne
-- statement:
--   The Norm Sign Even construction uses the conj ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTotallyRealEvenNegPlacesLocalNorm.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTotallyRealEvenNegPlacesLocalNorm.lean#L18-L27

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
import Definitions.hex_54.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealSubfieldNegativeTwoPlacesNormEverywherStatement
import Definitions.hex_da.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTotallyRealEvenNegPlacesLocalNorm
import Theorems.hex_6f.hex_31.Thm_GlobalTheory_CuspRep_InfType_conj_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.NormSignEven
variable {M : Type} [Field M] [NumberField M]

theorem GlobalTheory.NormSignEven.conj_ne {σ : M →+* M} (hσ : σ ≠ RingHom.id M)
    (hc : ∀ (φ : M →+* ℂ) (x : M), φ (σ x) = (starRingEnd ℂ) (φ x)) (φ : M →+* ℂ) :
    ComplexEmbedding.conjugate φ ≠ φ := by sorry
