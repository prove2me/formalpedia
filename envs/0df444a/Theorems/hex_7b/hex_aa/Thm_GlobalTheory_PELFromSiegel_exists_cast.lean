-- Prove2me | Theorems.hex_7b.hex_aa.Thm_GlobalTheory_PELFromSiegel_exists_cast
-- name    : GlobalTheory.PELFromSiegel.exists_cast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:47:32.300825+00:00
-- url     : https://prove2.me/theorems/7baa61e1-0a69-52e6-a722-e340005076df
-- title:
--   PELFrom Siegel: exists cast
-- statement:
--   The PELFrom Siegel construction uses the exists cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SymplecticDatumModuliFamily.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SymplecticDatumModuliFamily.lean#L19-L24

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_86.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPELTripleOfDenseFibresStatement
import Definitions.hex_56.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelExtensionOverDvrStatement
import Definitions.hex_e7.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PelObjectFibreFromComplexCharZeroStatement
import Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancelStatement
import Definitions.hex_35.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticDatumModuliFamily
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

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
open GlobalTheory GlobalTheory.PELFromSiegel

theorem GlobalTheory.PELFromSiegel.exists_cast {o : Type} [CommRing o] {g k : ℕ} {J : Type} {b : TBase o k} {S : Scheme.{0}} {s₁ s₂ : S ⟶ Sp o}
    (e : s₁ = s₂) (t : TObj g k J b s₁) :
    ∃ u : TObj g k J b s₂, ∀ (S' : Scheme.{0}) (s' : S' ⟶ Sp o) (t' : TObj g k J b s') (f : S ⟶ S'),
      TMap t t' f → TMap u t' f := by sorry
