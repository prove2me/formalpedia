-- Prove2me | Theorems.hex_6a.hex_88.Thm_GlobalTheory_T_isAffineOpen_preimage_translates_separated_grp
-- name    : GlobalTheory.T.isAffineOpen_preimage_translates_separated_grp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:15:49.507345+00:00
-- url     : https://prove2.me/theorems/6a8802fc-317c-5533-abc5-4c0cf7195e36
-- title:
--   T: is Affine Open preimage translates separated grp
-- statement:
--   The T construction uses the is Affine Open preimage translates separated grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAffineOpenPreimageTranslatesSeparatedGrpStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAffineOpenPreimageTranslatesSeparatedGrpStatement.lean#L10-L11

import Mathlib
import Definitions.hex_c2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageTranslatesSeparatedGrp
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_57.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageTranslatesSeparatedGrpStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isAffineOpen_preimage_translates_separated_grp : ∀ (R' : Type) [CommRing R'] (G' : Over (Sp R')) [GrpObj G'], IsSeparated G'.hom → ∀ (a : 𝟙_ (Over (Sp R')) ⟶ G') (W : G'.left.Opens), IsAffineOpen W → IsAffineOpen ((𝟙 G' * (toUnit G' ≫ a)).left ⁻¹ᵁ W ⊓ (𝟙 G' * (toUnit G' ≫ a⁻¹)).left ⁻¹ᵁ W) := by sorry
