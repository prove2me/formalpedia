-- Prove2me | Theorems.hex_da.hex_72.Thm_P2M_GlobalTheory_T_exists_lift_of_isProper_of_isHom_id__9235aa6ace80
-- name    : P2M_GlobalTheory_T_exists_lift_of_isProper_of_isHom_id__9235aa6ace80
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:01.121201+00:00
-- url     : https://prove2.me/theorems/da72c2d2-908e-55f0-8805-4a12609fd1b1
-- title:
--   P2 M Global Theory T exists lift of is Proper of is Hom id  9235aa6ace80: P2 M Global Theory T exists lift of is Proper of is Hom id  9235aa6ace80
-- statement:
--   The P2 M Global Theory T exists lift of is Proper of is Hom id  9235aa6ace80 construction uses the P2 M Global Theory T exists lift of is Proper of is Hom id  9235aa6ace80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftOfIsProperOfIsHomIdStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftOfIsProperOfIsHomIdStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftOfIsProperOfIsHomId
import Mathlib
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_e9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftOfIsProperOfIsHomIdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_lift_of_isProper_of_isHom_id__9235aa6ace80 : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (Y M : RatModel o Ω) (q : Y.Z ⟶ M.Z), M.IsHom Y (AlgHom.id o Ω) q → IsProper q → ∀ (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z), ∃ y' : Sp (OO p) ⟶ Y.Z, y' ≫ q = y := by sorry

alias «GlobalTheory».«T».«exists_lift_of_isProper_of_isHom_id'» := P2M_GlobalTheory_T_exists_lift_of_isProper_of_isHom_id__9235aa6ace80
