-- Prove2me | Theorems.hex_c2.hex_d5.Thm_GlobalTheory_EtC_TwMulSurj_good_add
-- name    : GlobalTheory.EtC.TwMulSurj.good_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:56:40.531629+00:00
-- url     : https://prove2.me/theorems/c2d5aadd-44ba-5f1e-9043-73ff7c5001ad
-- title:
--   Tw Mul Surj: good add
-- statement:
--   The Tw Mul Surj construction uses the good add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistMulDegreeZeroLocallySurjective.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistMulDegreeZeroLocallySurjective.lean#L82-L84

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_39.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistMulDegreeZeroLocallySurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TwMulSurj
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.TwMulSurj.good_add {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} {x x' : Sec G U} (h : Good φ U x) (h' : Good φ U x') :
    Good φ U (x + x') := by sorry
