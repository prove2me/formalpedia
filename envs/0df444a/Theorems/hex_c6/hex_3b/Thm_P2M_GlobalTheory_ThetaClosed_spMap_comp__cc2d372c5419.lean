-- Prove2me | Theorems.hex_c6.hex_3b.Thm_P2M_GlobalTheory_ThetaClosed_spMap_comp__cc2d372c5419
-- name    : P2M_GlobalTheory_ThetaClosed_spMap_comp__cc2d372c5419
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:10:05.313364+00:00
-- url     : https://prove2.me/theorems/c63b8a5f-e42a-5e80-a6d4-01ba30fd0b04
-- title:
--   P2 M Global Theory Theta Closed sp Map comp  cc2d372c5419: P2 M Global Theory Theta Closed sp Map comp  cc2d372c5419
-- statement:
--   The P2 M Global Theory Theta Closed sp Map comp  cc2d372c5419 construction uses the P2 M Global Theory Theta Closed sp Map comp  cc2d372c5419 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsIdealOfLocally.lean#L212-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsIdealOfLocally.lean#L212-L213

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_cb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChangeStatement
import Definitions.hex_9f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBaseStatement
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnitStatement
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasThStatement
import Definitions.hex_a4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIdealOfLocally
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ThetaClosed
variable {o : Type} [CommRing o] {g N' : ℕ} {J : Type} {b : TBase o (N' ^ 2)} {S : Scheme.{0}} {s : S ⟶ Sp o}
  (t : TObj g (N' ^ 2) J b s)

theorem P2M_GlobalTheory_ThetaClosed_spMap_comp__cc2d372c5419 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (y : R →+* R') (φ : R' →+* R'') :
    spMap φ ≫ spMap y = spMap (φ.comp y) := by sorry

alias «GlobalTheory».«ThetaClosed».«spMap_comp'» := P2M_GlobalTheory_ThetaClosed_spMap_comp__cc2d372c5419
