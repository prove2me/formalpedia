-- Prove2me | Theorems.hex_a5.hex_75.Thm_GlobalTheory_CNorm_exists_norm_eq_of_coprime_pow
-- name    : GlobalTheory.CNorm.exists_norm_eq_of_coprime_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:07:42.464458+00:00
-- url     : https://prove2.me/theorems/a57543f6-0e65-50fb-84e7-95c05ee1c47c
-- title:
--   CNorm: exists norm eq of coprime pow
-- statement:
--   The CNorm construction uses the exists norm eq of coprime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NpOfOddPrimeDegree.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NpOfOddPrimeDegree.lean#L33-L40

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_44.hex_50.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRingHomAdicCompletionUnder
import Definitions.hex_f9.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPushoutPrimitiveRoot
import Definitions.hex_e8.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NpOfFinrankPrimeOfIsPrimitiveRoot
import Definitions.hex_ad.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsNormFromBaseChangeBaseChangeProperties
import Definitions.hex_b4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NpOfOddPrimeDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.exists_norm_eq_of_coprime_pow {F E : Type} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {m n : ℕ} (hc : Nat.Coprime m n) {x : F} (hx : x ≠ 0) {a b : E}
    (ha : Algebra.norm F a = x ^ m) (hb : Algebra.norm F b = x ^ n) :
    ∃ y : E, Algebra.norm F y = x := by sorry
