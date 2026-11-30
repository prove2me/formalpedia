-- Prove2me | Theorems.hex_82.hex_2c.Thm_GlobalTheory_EtC_TwMulSurj_loc_top
-- name    : GlobalTheory.EtC.TwMulSurj.loc_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:56:51.944472+00:00
-- url     : https://prove2.me/theorems/822c2961-b69c-5aec-9b8c-0e4f9120d7b2
-- title:
--   Tw Mul Surj: loc top
-- statement:
--   The Tw Mul Surj construction uses the loc top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistMulDegreeZeroLocallySurjective.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistMulDegreeZeroLocallySurjective.lean#L12-L13

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_39.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistMulDegreeZeroLocallySurjective
import Theorems.hex_b4.hex_57.Thm_GlobalTheory_EtC_loc_top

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

theorem GlobalTheory.EtC.TwMulSurj.loc_top (U : Scheme.{0}) {P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (h : ∀ V g, P V g) : Loc U P := by sorry
