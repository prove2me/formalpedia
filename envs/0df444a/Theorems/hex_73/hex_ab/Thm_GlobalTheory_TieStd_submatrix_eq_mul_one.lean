-- Prove2me | Theorems.hex_73.hex_ab.Thm_GlobalTheory_TieStd_submatrix_eq_mul_one
-- name    : GlobalTheory.TieStd.submatrix_eq_mul_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:14:05.694754+00:00
-- url     : https://prove2.me/theorems/73ab0623-a3c3-5e1f-a2d3-43288fe0e280
-- title:
--   Tie Std: submatrix eq mul one
-- statement:
--   The Tie Std construction uses the submatrix eq mul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviSubgroupLeGradedIsotropicFlagLevi.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviSubgroupLeGradedIsotropicFlagLevi.lean#L13-L15

import Mathlib
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_8b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTSubmatrixMul
import Definitions.hex_d6.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSubgroupLeGradedIsotropicFlagLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open scoped TensorProduct
open GlobalTheory GlobalTheory.TieStd

theorem GlobalTheory.TieStd.submatrix_eq_mul_one {R : Type} [CommRing R] {m n p : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (e : Fin p → Fin n) : A.submatrix id e = A * (1 : Matrix (Fin n) (Fin n) R).submatrix id e := by sorry
