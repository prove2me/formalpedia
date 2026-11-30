-- Prove2me | Theorems.hex_49.hex_e8.Thm_GlobalTheory_EtC_mv_map_shortExact
-- name    : GlobalTheory.EtC.mv_map_shortExact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:51:53.526983+00:00
-- url     : https://prove2.me/theorems/49e8801f-3699-4cee-b6be-bc8d9a236c7d
-- title:
--   Et C: mv map short Exact
-- statement:
--   The Et C construction uses the mv map short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceChainsMayerVietorisShortExact.lean#L45-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceChainsMayerVietorisShortExact.lean#L45-L54

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_04.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceChainsMayerVietorisShortExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
universe u

theorem GlobalTheory.EtC.mv_map_shortExact {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B] (T : A ⥤ B) [T.Additive]
    {W X Y Z : A} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {W' X' Y' Z' : B} {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (iW : T.obj W ≅ W') (iX : T.obj X ≅ X') (iY : T.obj Y ≅ Y') (iZ : T.obj Z ≅ Z')
    (ha : T.map a ≫ iX.hom = iW.hom ≫ a') (hb : T.map b ≫ iY.hom = iW.hom ≫ b')
    (hf : T.map f ≫ iZ.hom = iX.hom ≫ f') (hg : T.map g ≫ iZ.hom = iY.hom ≫ g')
    (w : biprod.lift a (-b) ≫ biprod.desc f g = 0) (w' : biprod.lift a' (-b') ≫ biprod.desc f' g' = 0)
    (h : (ShortComplex.mk _ _ w').ShortExact) : ((ShortComplex.mk _ _ w).map T).ShortExact := by sorry
