-- Prove2me | Theorems.hex_ca.hex_eb.Thm_P2M_LateralTheory_E_E8_ExciseCut_ConeZeroPf_hb__7bc740e4efc4
-- name    : P2M_LateralTheory_E_E8_ExciseCut_ConeZeroPf_hb__7bc740e4efc4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:41:41.414134+00:00
-- url     : https://prove2.me/theorems/caeb1314-bf74-5102-8a16-f7f8de251810
-- title:
--   P2 M Lateral Theory E E8 Excise Cut Cone Zero Pf hb  7bc740e4efc4: P2 M Lateral Theory E E8 Excise Cut Cone Zero Pf hb  7bc740e4efc4
-- statement:
--   The P2 M Lateral Theory E E8 Excise Cut Cone Zero Pf hb  7bc740e4efc4 construction uses the P2 M Lateral Theory E E8 Excise Cut Cone Zero Pf hb  7bc740e4efc4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConeZeroPf.lean#L37-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConeZeroPf.lean#L37-L50

import Definitions.hex_68.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_LeafExciseCut
import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeZeroPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC Pretriangulated
open LateralTheory LateralTheory.E LateralTheory.E.E8 LateralTheory.E.E8.ExciseCut LateralTheory.E.E8.ExciseCut.ConeZeroPf
universe u v
variable (R : Type) [CommRing R]

theorem P2M_LateralTheory_E_E8_ExciseCut_ConeZeroPf_hb__7bc740e4efc4 {K L : Cx R} (φ : K ⟶ L) (F : Shv R) (hb : ∀ n, Function.Bijective (HK.pull R φ F n)) (n : ℤ) :
    Function.Bijective (fun g : (HomotopyCategory.quotient (Shv R) (ComplexShape.up ℤ)).obj L ⟶
      (HomotopyCategory.quotient (Shv R) (ComplexShape.up ℤ)).obj ((res R F)⟦n⟧) =>
      (HomotopyCategory.quotient (Shv R) (ComplexShape.up ℤ)).map φ ≫ g) := by sorry

alias «LateralTheory».«E».«E8».«ExciseCut».«ConeZeroPf».«hb'» := P2M_LateralTheory_E_E8_ExciseCut_ConeZeroPf_hb__7bc740e4efc4
