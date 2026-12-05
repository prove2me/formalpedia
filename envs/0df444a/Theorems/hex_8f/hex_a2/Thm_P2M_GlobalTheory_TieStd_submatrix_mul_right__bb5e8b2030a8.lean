-- Prove2me | Theorems.hex_8f.hex_a2.Thm_P2M_GlobalTheory_TieStd_submatrix_mul_right__bb5e8b2030a8
-- name    : P2M_GlobalTheory_TieStd_submatrix_mul_right__bb5e8b2030a8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:26:19.993348+00:00
-- url     : https://prove2.me/theorems/8fa2162d-7aa4-5afe-b90e-3a6040de7e26
-- title:
--   P2 M Global Theory Tie Std submatrix mul right  bb5e8b2030a8: P2 M Global Theory Tie Std submatrix mul right  bb5e8b2030a8
-- statement:
--   The P2 M Global Theory Tie Std submatrix mul right  bb5e8b2030a8 construction uses the P2 M Global Theory Tie Std submatrix mul right  bb5e8b2030a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviSubgroupLeGradedIsotropicFlagLevi.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviSubgroupLeGradedIsotropicFlagLevi.lean#L9-L11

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

theorem P2M_GlobalTheory_TieStd_submatrix_mul_right__bb5e8b2030a8 {R : Type} [CommRing R] {m n o p : ℕ} (P : Matrix (Fin m) (Fin n) R)
    (Q : Matrix (Fin n) (Fin o) R) (e : Fin p → Fin o) : (P * Q).submatrix id e = P * Q.submatrix id e := by sorry

alias «GlobalTheory».«TieStd».«submatrix_mul_right'» := P2M_GlobalTheory_TieStd_submatrix_mul_right__bb5e8b2030a8
