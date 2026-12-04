-- Prove2me | Theorems.hex_7f.hex_fd.Thm_GlobalTheory_ThetaSpecialise_exists_families
-- name    : GlobalTheory.ThetaSpecialise.exists_families
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:31:38.143593+00:00
-- url     : https://prove2.me/theorems/7ffdb0d4-778b-5044-9797-8d630377f7dd
-- title:
--   Theta Specialise: exists families
-- statement:
--   The Theta Specialise construction uses the exists families property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/QkToAkUSpecialises.lean#L38-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/QkToAkUSpecialises.lean#L38-L152

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_a8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PowEqOneOfInjective
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkBaseChange
import Definitions.hex_b9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PtEqOfProportional
import Definitions.hex_a7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPhiRelSmul
import Definitions.hex_57.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecExpandsAtOfIntegralFamily
import Definitions.hex_2c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PhiSpecialises
import Definitions.hex_2b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThetaOfPowEqOne
import Definitions.hex_31.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIntegralFamiliesSpanGenerateValuationRingsStatement
import Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUSpecialises
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaSpecialise
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange GlobalTheory.ThetaScalar GlobalTheory.ThetaBaseChange
set_option maxHeartbeats 1600000

theorem GlobalTheory.ThetaSpecialise.exists_families (hL : Laws) (hT : DVR.TwistBaseChangeStatement) {R R' : Type} [CommRing R] [IsDomain R]
    [CommRing R'] [IsDomain R'] {I : Ideal R} {I' : Ideal R'} (hR : AdmBase R I) (φ : R →+* R') (D : DegData R I)
    (D' : DegData R' I') (hD : IsPullDeg φ D.toPre D'.toPre) {S : Type} [CommRing S] [IsDomain S] [ValuationRing S]
    (σ : R →+* S) {F : Type} [Field F] [Algebra (FractionRing R) F] (g : S →+* F) (hg : Function.Injective g)
    (ρ : TF (R := R) F ⟶ Over.mk (specOf σ)) (hρ : ρ.left = specOf g) {F' : Type} [Field F']
    [Algebra (FractionRing R') F'] (π : S →+* F') (hπl : IsLocalHom π)
    (hπ : ∀ r : R, π (σ r) = algebraMap (FractionRing R') F' (algebraMap R' (FractionRing R') (φ r)))
    (hτ' : specOf π ≫ specOf σ = (jFK (R := R') F' ≫ jK R') ≫ specOf φ)
    (k : ℕ) (hk : 1 ≤ k) (gp : GtPt D.toPre (Over.mk (specOf σ))) (p₀ : QkPt D.toPre F k) (p₁ : QkPt D'.toPre F' k)
    (h₁ : GtPt.IsPullF F ρ.left gp p₀.g) (h₂ : p₁.y = hD.xe.symm p₀.y)
    (h₃ : p₁.g.b.left ≫ (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf φ)) = specOf π ≫ gp.b.left)
    (h₄ : ∀ χ, PMaps hD.w (DegPre.gtφ D'.toPre F' p₁.g.b χ)
      (DegPre.gtφT D.toPre (Over.mk (specOf σ)) gp.b (hD.xe χ)) DegPre.gtε (p₁.g.s χ) (gp.s (hD.xe χ)) (specOf π)) :
    ∃ (n : ℕ) (F₀ : Fin n → Fam D.toPre (FractionRing R) k) (f : Fin n → ∀ α, D.toPre.SecB k α)
      (f' : Fin n → ∀ α, D'.toPre.SecB k α) (s : Fin n → Fam D.toPre F k) (s' : Fin n → Fam D'.toPre F' k)
      (c : Fin n → Fin n → S)
      (ν : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p₀.g.b) (DegPre.lineε k)))
      (ν' : LB.Gen (LB.LinComb D'.toPre.P.L (DegPre.lineφ D'.toPre F' p₁.g.b) (DegPre.lineε k))),
      ν.IsGen ∧ ν'.IsGen ∧
      (∀ i α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing R) α) (DegPre.famε k) ((F₀ i).s α)
        (D.toPre.famφB α) (DegPre.famε k) (f i α) (DegPre.prB D.toPre (FractionRing R)).left 1) ∧
      (∀ i x, PSec hD.w (D'.toPre.famφB x) (D.toPre.famφB (hD.xe x)) (DegPre.famε k)
        (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf φ)) (f' i x) (f i (hD.xe x))) ∧
      (∀ i α, IsPull (DegPre.prB D.toPre F).left ((s i).s α) (f i α)) ∧
      (∀ i α, IsPull (DegPre.prB D'.toPre F').left ((s' i).s α) (f' i α)) ∧
      Submodule.span F' (Set.range s') = ⊤ ∧
      ∀ i, PhiRel D.toPre F k p₀ ν (s i) (∑ l, g (c i l) • s l) ∧
        PhiRel D'.toPre F' k p₁ ν' (s' i) (∑ l, π (c i l) • s' l) := by sorry
