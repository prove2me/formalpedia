-- Prove2me | Theorems.hex_c2.hex_7d.Thm_P2M_GlobalTheory_T_exists_quasiInverse_isogeny__841dbd7d7f32
-- name    : P2M_GlobalTheory_T_exists_quasiInverse_isogeny__841dbd7d7f32
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:44:39.270308+00:00
-- url     : https://prove2.me/theorems/c27d134d-1bbd-53f5-a44d-bca917ebb6a6
-- title:
--   P2 M Global Theory T exists quasi Inverse isogeny  841dbd7d7f32: P2 M Global Theory T exists quasi Inverse isogeny  841dbd7d7f32
-- statement:
--   The P2 M Global Theory T exists quasi Inverse isogeny  841dbd7d7f32 construction uses the P2 M Global Theory T exists quasi Inverse isogeny  841dbd7d7f32 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuasiInverseIsogenyStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuasiInverseIsogenyStatement.lean#L10-L11

import Mathlib
import Definitions.hex_8c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInverseIsogeny
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_e2.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInverseIsogenyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_quasiInverse_isogeny__841dbd7d7f32 : ∀ (K : Type) [Field K] (A B : AbVar K) (f : A ⟶ B), IsIsogeny f → ∃ (n : ℕ) (g : B ⟶ A), 0 < n ∧ IsIsogeny g ∧ f ≫ g = n • 𝟙 A ∧ g ≫ f = n • 𝟙 B := by sorry

alias «GlobalTheory».«T».«exists_quasiInverse_isogeny'» := P2M_GlobalTheory_T_exists_quasiInverse_isogeny__841dbd7d7f32
