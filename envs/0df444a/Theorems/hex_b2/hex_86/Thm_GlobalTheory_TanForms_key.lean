-- Prove2me | Theorems.hex_b2.hex_86.Thm_GlobalTheory_TanForms_key
-- name    : GlobalTheory.TanForms.key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:55:11.381204+00:00
-- url     : https://prove2.me/theorems/b28623e6-5ab7-5378-ab3f-ab0123a3c138
-- title:
--   Tan Forms: key
-- statement:
--   The Tan Forms construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalOneFormsIsBaseChangeTangentRep.lean#L197-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalOneFormsIsBaseChangeTangentRep.lean#L197-L224

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_35.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HopfLaurent
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_f9.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueRingHomOfSqZeroExtPointAffineStatement
import Definitions.hex_57.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslationSqZeroPointsUnitToPointStatement
import Definitions.hex_0e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalOneFormsIsBaseChangeTangentRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh GlobalTheory.AbTan
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TanForms
variable {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A] {W : Type} [AddCommGroup W] [Module R W]
variable (tr : TanRep A W) {τ : TrTy A} (hb : TrBij A τ) (hn : TrNat A τ) (U : A.left.affineOpens)
  {M : Type} [AddCommGroup M] [Module (Sec A.hom U.1) M] [Module (Sec A.hom U.1)ᵐᵒᵖ M]
  [IsCentralScalar (Sec A.hom U.1) M] [Module R M] [IsScalarTower R (Sec A.hom U.1) M]
include hb hn

theorem GlobalTheory.TanForms.key (ψ : Ω[Sec A.hom U.1⁄R] →ₗ[Sec A.hom U.1] M) :
    tr.Φ (back A U τ (pt A U (ψ.compDer (D R (Sec A.hom U.1))))) = (ψ.restrictScalars R) ∘ₗ eU tr τ U := by sorry
