-- Prove2me | Theorems.hex_a6.hex_2c.Thm_GroundTheory_Global_Elliptic_isIntegral_of_isIntegral_add_natCast
-- name    : GroundTheory.Global.Elliptic.isIntegral_of_isIntegral_add_natCast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:57:19.091991+00:00
-- url     : https://prove2.me/theorems/a62c941a-1586-57cc-a2c8-cbe875813aa3
-- title:
--   Elliptic: is Integral of is Integral add nat Cast
-- statement:
--   The Elliptic construction uses the is Integral of is Integral add nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFields.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFields.lean#L55-L58

import Mathlib
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Definitions.hex_4e.hex_b9.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFields
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian
variable {F : Type*} [Field F] [Algebra F ℂ] (A : WeierstrassCurve F)
omit [Algebra F ℂ]

theorem GroundTheory.Global.Elliptic.isIntegral_of_isIntegral_add_natCast {B : Type*} [CommRing B] [Algebra F B] {x : B} (n : ℕ)
    (hx : IsIntegral F (x + n)) : IsIntegral F x := by sorry
