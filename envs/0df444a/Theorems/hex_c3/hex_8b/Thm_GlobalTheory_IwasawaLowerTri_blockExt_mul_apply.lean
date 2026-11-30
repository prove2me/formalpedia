-- Prove2me | Theorems.hex_c3.hex_8b.Thm_GlobalTheory_IwasawaLowerTri_blockExt_mul_apply
-- name    : GlobalTheory.IwasawaLowerTri.blockExt_mul_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:30.165938+00:00
-- url     : https://prove2.me/theorems/c38bde27-afb7-47f3-ab98-e25cce2e5464
-- title:
--   Iwasawa Lower Tri: block Ext mul apply
-- statement:
--   The Iwasawa Lower Tri construction uses the block Ext mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralUnimodularMulLowerTriangularOfDetN.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralUnimodularMulLowerTriangularOfDetN.lean#L88-L93

import Mathlib
import Definitions.hex_a6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnimodularMulLowerTriangularOfDetN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open GlobalTheory.IwasawaLowerTri
variable (V F : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field F] [Algebra V F] [IsFractionRing V F]

theorem GlobalTheory.IwasawaLowerTri.blockExt_mul_apply {n : ℕ} (k : Matrix (Fin n) (Fin n) V) (A : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (a : Fin n) (j : Fin (n+1)) :
    ((blockExt V k).map (algebraMap V F) * A) a.castSucc j =
      (k.map (algebraMap V F) * A.submatrix Fin.castSucc id) a j := by sorry
