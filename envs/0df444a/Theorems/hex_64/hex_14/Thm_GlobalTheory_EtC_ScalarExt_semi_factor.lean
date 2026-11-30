-- Prove2me | Theorems.hex_64.hex_14.Thm_GlobalTheory_EtC_ScalarExt_semi_factor
-- name    : GlobalTheory.EtC.ScalarExt.semi_factor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:17:44.028138+00:00
-- url     : https://prove2.me/theorems/64140e7b-c412-5be6-8f43-cd36dd06a0e1
-- title:
--   Scalar Ext: semi factor
-- statement:
--   The Scalar Ext construction uses the semi factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZmodSemilinear.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZmodSemilinear.lean#L63-L71

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_06.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodSemilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ScalarExt
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable {φ}

theorem GlobalTheory.EtC.ScalarExt.semi_factor {I : Cx R} {J : Cx S} (σ : SemiMap I J)
    (hl : ∀ (U : Scheme.{0}) (s : ℤ) (r : ULift.{1} R) (a : Sec (I.X s) U), σ.app U s (r • a) = liftHom φ r • σ.app U s a)
    (U : Scheme.{0}) (s : ℤ) (a : Sec (I.X s) U) :
    σ.app U s a = Sec.map ((semiBar σ hl).f s) ((unitSemi I).app U s a) := by sorry
