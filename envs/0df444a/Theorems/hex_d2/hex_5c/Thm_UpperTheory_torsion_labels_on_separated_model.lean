-- Prove2me | Theorems.hex_d2.hex_5c.Thm_UpperTheory_torsion_labels_on_separated_model
-- name    : UpperTheory.torsion_labels_on_separated_model
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:32:37.721763+00:00
-- url     : https://prove2.me/theorems/d25c3865-d156-5bb1-ae99-21d9f4fab65f
-- title:
--   Upper Theory: torsion labels on separated model
-- statement:
--   The Upper Theory construction uses the torsion labels on separated model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/TorsionLabelsOnSeparatedModel.lean#L249-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/TorsionLabelsOnSeparatedModel.lean#L249-L306

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_eb.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointExtensionSplit
import Definitions.hex_af.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocallyOfFiniteTypeKer
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_01.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecialisationWithThetaPoint
import Definitions.hex_ec.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionSectionPullbackStatement
import Definitions.hex_cc.hex_15.Def_Development_AutomorphicArithmetic_DivisorFrames_TorsionLabelsOnSeparatedModel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame
open UpperTheory.SpecLab GlobalTheory.HTMap GlobalTheory.HtChar GlobalTheory.HtGen

theorem UpperTheory.torsion_labels_on_separated_model :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)) [IsLocallyNoetherian Z.X], Z.X.IsSeparated → ∀ (K : Type) [Field K] [CharZero K] (y₀ : Sp K ⟶ Xo.XF c) (q : ℕ), q ≠ 0 → GlobalTheory.HtGen.SplitK Z.t (y₀ ≫ Z.j) q → ∀ (lb : Dw.La → (Over.mk y₀ ⟶ Z.oF.t.G)) (ζ : Kˣ), IsLabel Z y₀ q lb ζ → ∀ χ : Dw.La → (GlobalTheory.HtGen.TorsK Z.t (y₀ ≫ Z.j) q →* Kˣ), (∀ a b (k : GlobalTheory.HtGen.TorsK Z.t (y₀ ≫ Z.j) q), k.1.left = (lb b).left ≫ Z.m.φ → χ a k = ζ ^ Dw.EF a b) → ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsLocalRing R] [Algebra R K] [IsFractionRing R K] (x : Sp R ⟶ Z.X), spMap (algebraMap R K) ≫ x = y₀ ≫ Z.j → ∀ (p : ℕ) [Fact p.Prime] (ψ : R →+* ↥(intO ℂ_[p])) (z : Sp ↥(intO ℂ_[p]) ⟶ Z.X) (y : Sp ℂ_[p] ⟶ Xo.XF c), IsLocalHom ψ → spMap ψ ≫ x = z → spMap (intO ℂ_[p]).subtype ≫ z = y ≫ Z.j → ∀ ch : Dw.La → TorsChar Z.t z q, (∀ a, GlobalTheory.HtGen.InducedBy (χ a) x (algebraMap R K) ψ (ch a)) → WeilLab Z (intO ℂ_[p]).subtype z y q ch := by sorry
