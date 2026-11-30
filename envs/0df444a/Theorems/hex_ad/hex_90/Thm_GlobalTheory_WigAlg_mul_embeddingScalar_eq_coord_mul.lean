-- Prove2me | Theorems.hex_ad.hex_90.Thm_GlobalTheory_WigAlg_mul_embeddingScalar_eq_coord_mul
-- name    : GlobalTheory.WigAlg.mul_embeddingScalar_eq_coord_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:17:58.725805+00:00
-- url     : https://prove2.me/theorems/ad90efe9-ab80-50c9-b79e-daf2f775fdb9
-- title:
--   Wig Alg: mul embedding Scalar eq coord mul
-- statement:
--   The Wig Alg construction uses the mul embedding Scalar eq coord mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCoordinateMatrixEquivariant.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCoordinateMatrixEquivariant.lean#L8-L16

import Definitions.hex_68.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Tpr
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_bf.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCoordinateMatrixEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct
open GlobalTheory GlobalTheory.WigAlg

theorem GlobalTheory.WigAlg.mul_embeddingScalar_eq_coord_mul {E : Type} [Field E] (τ : E →+* ℂ) (c : Cinf E) (z : ℂ) :
    c * atEmb τ z = atEmb τ (coord τ c * z) := by sorry
