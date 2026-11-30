-- Prove2me | Theorems.hex_c6.hex_2f.Thm_GlobalTheory_ScalInt_mul_single_mul_apply
-- name    : GlobalTheory.ScalInt.mul_single_mul_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:45:20.726155+00:00
-- url     : https://prove2.me/theorems/c62ffda9-3bed-566b-927d-972e1bc52d8c
-- title:
--   Scal Int: mul single mul apply
-- statement:
--   The Scal Int construction uses the mul single mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsScalarMulIntegralOfNormalizesSymmetricLevel.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsScalarMulIntegralOfNormalizesSymmetricLevel.lean#L60-L65

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymEdgeStableSubmoduleEqTopStatement
import Definitions.hex_b6.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KerReductionLeRangeReductionOfMulEqSmulStatement
import Definitions.hex_ca.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsScalarMulIntegralOfNormalizesSymmetricLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.ScalInt

theorem GlobalTheory.ScalInt.mul_single_mul_apply {n : ℕ} {R : Type} [CommRing R] (A B : Matrix (Fin n) (Fin n) R) (a b i j : Fin n) (c : R) :
    (A * Matrix.single a b c * B) i j = A i a * c * B b j := by sorry
