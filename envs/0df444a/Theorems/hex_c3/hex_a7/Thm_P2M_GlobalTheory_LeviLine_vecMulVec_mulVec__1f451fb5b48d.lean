-- Prove2me | Theorems.hex_c3.hex_a7.Thm_P2M_GlobalTheory_LeviLine_vecMulVec_mulVec__1f451fb5b48d
-- name    : P2M_GlobalTheory_LeviLine_vecMulVec_mulVec__1f451fb5b48d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T23:11:17.45832+00:00
-- url     : https://prove2.me/theorems/c3a77b40-88a9-561c-a921-12a8edab8a51
-- title:
--   P2 M Global Theory Levi Line vec Mul Vec mul Vec  1f451fb5b48d: P2 M Global Theory Levi Line vec Mul Vec mul Vec  1f451fb5b48d
-- statement:
--   The P2 M Global Theory Levi Line vec Mul Vec mul Vec  1f451fb5b48d construction uses the P2 M Global Theory Levi Line vec Mul Vec mul Vec  1f451fb5b48d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleAdaptedPlaneLocalFactor.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleAdaptedPlaneLocalFactor.lean#L42-L45

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_66.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TensorIdeleNormalizedAbsIdeleHalfAtInfinity
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneLocalFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LeviLine
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
variable (c : R →+* R) (J : Matrix (Fin n) (Fin n) R)

theorem P2M_GlobalTheory_LeviLine_vecMulVec_mulVec__1f451fb5b48d (x a z : Fin n → R) : vecMulVec x a *ᵥ z = (a ⬝ᵥ z) • x := by sorry

alias «GlobalTheory».«LeviLine».«vecMulVec_mulVec'» := P2M_GlobalTheory_LeviLine_vecMulVec_mulVec__1f451fb5b48d
