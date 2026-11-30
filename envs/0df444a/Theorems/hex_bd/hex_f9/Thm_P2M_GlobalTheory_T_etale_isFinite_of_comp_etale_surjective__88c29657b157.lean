-- Prove2me | Theorems.hex_bd.hex_f9.Thm_P2M_GlobalTheory_T_etale_isFinite_of_comp_etale_surjective__88c29657b157
-- name    : P2M_GlobalTheory_T_etale_isFinite_of_comp_etale_surjective__88c29657b157
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:03:16.484453+00:00
-- url     : https://prove2.me/theorems/bdf9ee80-b7b5-51d4-8407-b10ba709b708
-- title:
--   P2 M Global Theory T etale is Finite of comp etale surjective  88c29657b157: P2 M Global Theory T etale is Finite of comp etale surjective  88c29657b157
-- statement:
--   The P2 M Global Theory T etale is Finite of comp etale surjective  88c29657b157 construction uses the P2 M Global Theory T etale is Finite of comp etale surjective  88c29657b157 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIsFiniteOfCompEtaleSurjectiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIsFiniteOfCompEtaleSurjectiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIsFiniteOfCompEtaleSurjective
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_a0.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIsFiniteOfCompEtaleSurjectiveStatement
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_etale_isFinite_of_comp_etale_surjective__88c29657b157 : ∀ (X Y Z : Scheme.{0}) (h : X ⟶ Y) (f : Y ⟶ Z), Etale h → Surjective h → Etale (h ≫ f) → IsFinite (h ≫ f) → IsSeparated f → LocallyOfFiniteType f → Etale f ∧ IsFinite f := by sorry

alias «GlobalTheory».«T».«etale_isFinite_of_comp_etale_surjective'» := P2M_GlobalTheory_T_etale_isFinite_of_comp_etale_surjective__88c29657b157
