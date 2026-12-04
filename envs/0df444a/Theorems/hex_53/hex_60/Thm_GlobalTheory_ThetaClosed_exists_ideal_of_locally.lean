-- Prove2me | Theorems.hex_53.hex_60.Thm_GlobalTheory_ThetaClosed_exists_ideal_of_locally
-- name    : GlobalTheory.ThetaClosed.exists_ideal_of_locally
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:40:58.757154+00:00
-- url     : https://prove2.me/theorems/53600d6f-1790-5dd2-ad67-7ed1876431d1
-- title:
--   Theta Closed: exists ideal of locally
-- statement:
--   The Theta Closed construction uses the exists ideal of locally property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsIdealOfLocally.lean#L21-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsIdealOfLocally.lean#L21-L106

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
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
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

theorem GlobalTheory.ThetaClosed.exists_ideal_of_locally {R : Type} [CommRing R]
    (Q : ∀ (R' : Type) [CommRing R'], (R →+* R') → Prop)
    (bc : ∀ (R' R'' : Type) [CommRing R'] [CommRing R''] (y : R →+* R') (φ : R' →+* R''), Q R' y → Q R'' (φ.comp y))
    (loc : ∀ (R' : Type) [CommRing R'] (y : R →+* R'), (∀ q : Ideal R', q.IsPrime → ∃ f ∉ q,
      Q (Localization.Away f) ((algebraMap R' _).comp y)) → Q R' y)
    (cl : ∀ p : PrimeSpectrum R, ∃ f ∉ p.asIdeal, ∃ I : Ideal R, ∀ (R' : Type) [CommRing R'] (y : R →+* R'),
      IsUnit (y f) → (Q R' y ↔ ∀ r ∈ I, y r = 0)) :
    ∃ 𝔞 : Ideal R, ∀ (R' : Type) [CommRing R'] (y : R →+* R'), Q R' y ↔ ∀ r ∈ 𝔞, y r = 0 := by sorry
