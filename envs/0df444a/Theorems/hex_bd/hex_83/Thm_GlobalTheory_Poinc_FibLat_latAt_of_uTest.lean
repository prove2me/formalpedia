-- Prove2me | Theorems.hex_bd.hex_83.Thm_GlobalTheory_Poinc_FibLat_latAt_of_uTest
-- name    : GlobalTheory.Poinc.FibLat.latAt_of_uTest
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:07:24.900529+00:00
-- url     : https://prove2.me/theorems/bd8349ab-3d3e-5d13-aa84-03608b9a9fea
-- title:
--   Fib Lat: lat At of u Test
-- statement:
--   The Fib Lat construction uses the lat At of u Test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLabelledLatticeEquivOfCommonFibre.lean#L49-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLabelledLatticeEquivOfCommonFibre.lean#L49-L148

import Mathlib
import Definitions.hex_98.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtIffOfSpecializes
import Definitions.hex_97.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusTorsionPointStandardAlternatingForm
import Definitions.hex_f8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLabelMapTorsionCharacters
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_1d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomExtensionHolds
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackGenMap
import Definitions.hex_93.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndCharExistsOfIsMonHom
import Definitions.hex_8a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLabOntoAndKer
import Definitions.hex_78.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BetaPos
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_a5.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomRescaledRealisationSameGenericFibreStatement
import Definitions.hex_55.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreConstOfSpecialisationInvariantStatement
import Definitions.hex_6a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusRankEqRankThetaGroupOfPointPerpStatement
import Definitions.hex_39.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreSemiAbelianEndoTorsionExtendStatement
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreIsoSpecialisesToFieldPointsStatement
import Definitions.hex_b0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrFactorPointPadicAlgClosureStatement
import Definitions.hex_05.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndomorphismMatrixTorsionAdjointOnCharactersStatement
import Definitions.hex_dc.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeOfUniformisationEqModelLatticeStatement
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonPullbackSemiAbelianDvrStatement
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGroupOfPointEqAlongModelHomStatement
import Definitions.hex_5c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelledLatticeEquivOfCommonFibre
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.TorusPart
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Poinc.Eq8
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.FibLat

theorem GlobalTheory.Poinc.FibLat.latAt_of_uTest {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] [hA : ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real)
    (Y : RatModel o Ω) (hY : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme Y.Z) (G : Over Y.Z) [GrpObj G] [IsCommMonObj G] (hG : IsSemiAbelian G)
    (A₀ : Over (Sp Ω)) [GrpObj A₀] (a' : A₀.left ⟶ ρ.P.A.left) (ψ : A₀.left ⟶ G.left)
    (ha' : IsGrpPullback A₀ ρ.P.A (spMap S.R.val.toRingHom) a') (hψ : IsGrpPullback A₀ G Y.pt ψ)
    {I : Type} (e : I → (ρ.P.A ⟶ ρ.P.A)) (he : ∀ i, IsMonHom (e i)) (f : I → (G ⟶ G))
    (hef : ∀ i, ∃ e₀ : A₀ ⟶ A₀, e₀.left ≫ a' = a' ≫ (e i).left ∧ e₀.left ≫ ψ = ψ ≫ (f i).left)
    (gγ : S.Gam → (Over.mk Y.pt ⟶ G))
    (hγ : ∀ b, ∃ w : Sp Ω ⟶ A₀.left, w ≫ A₀.hom = 𝟙 _ ∧ w ≫ a' = spMap S.R.val.toRingHom ≫ (ρ.pt b).left ∧
      w ≫ ψ = (gγ b).left)
    (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ Y.Z) (hR : S.R ≤ Y.O ((gPt p ≫ y) (closedPoint (PadicAlgCl p))))
    (y₀ : S.R →+* PadicAlgCl p) (hy₀ : ∀ a : S.R, y₀ a = Y.val (gPt p ≫ y) a) (u : ρ.UTest p y₀) (l : u.Lab)
    (ζ : oˣ) (hζ : (ζ : o) = S.ζ ^ (S.r * S.N)) (H : AddSubgroup S.Gam) (hH : l.yy.ker = H)
    (hext : ∀ t ∈ S.perp H, ExtNear (gγ t) (y (cPt p))) :
    ∃ (m : I → u.D.toPre.X →+ u.D.toPre.X) (c : S.perp H → u.D.toPre.X →+ ZMod (S.r * S.N)),
      (∀ i, ∃ (F : u.G ⟶ u.G) (eA : u.A.A ⟶ u.A.A), IsMonHom F ∧ eA.left ≫ u.φ = u.φ ≫ (e i).left ∧
        eA.left ≫ genMap u.U = genMap u.U ≫ F.left ∧ EndChar u.U F (m i)) ∧
      (∀ t b α, l.yy b = QuotientAddGroup.mk α → c t α = eStd S.g _ t.1 b) ∧
      LatAt f (fun t : S.perp H => gγ t.1) ζ (S.r * S.N) m c (y (cPt p)) := by sorry
