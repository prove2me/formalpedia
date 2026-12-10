-- Prove2me | Theorems.hex_da.hex_83.Thm_GlobalTheory_KSFam_ksFamily
-- name    : GlobalTheory.KSFam.ksFamily
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T21:05:30.719873+00:00
-- url     : https://prove2.me/theorems/da83651f-f784-52bd-b10b-3d010db6e7a9
-- title:
--   KSFam: ks Family
-- statement:
--   The KSFam construction uses the ks Family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKodairaSpencerMatrixFirstOrderDeformation.lean#L38-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKodairaSpencerMatrixFirstOrderDeformation.lean#L38-L102

import Definitions.hex_20.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKSIffKsRel
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_51.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvRFrMapOfIsReduced
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumDualNumberEq
import Definitions.hex_1a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKSRIffIsKS
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_27.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionOfIsGrpPullback
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKodairaSpencerValueEndomorphismLiftStatement
import Definitions.hex_ef.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationFormIsotropicFiltrationStatement
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationFormAdjointCmActionModuliPointStatement
import Definitions.hex_be.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerUniqueValueAbelianSchemeCommRingStatement
import Definitions.hex_31.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentFrameOfFramedPointCommRingStatement
import Definitions.hex_49.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackBasisLiftCompatibleStatement
import Definitions.hex_b7.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerRowDualEigenvectorMemSpanRingStatement
import Definitions.hex_16.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKodairaSpencerMatrixFirstOrderDeformation
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.TangentOrigin
open GlobalTheory.FlagMod GlobalTheory.TopForm
open GlobalTheory.FlagTan (dimFlag psiSet TIx HIx VIx IsTanFrame IsDef IsVert KSIso kap)
open GlobalTheory.AllWt (exOf)
open scoped Classical
open GlobalTheory.DeRham GlobalTheory.Cris
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.KSFam

theorem GlobalTheory.KSFam.ksFamily : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} (hP : GlobalTheory.Published.AbelianDeRham) {S : Type} [CommRing S] [Algebra c.F S]
    (y : FrPt Xo c S) (x' : Sp (DualNumber S) ⟶ Xo.X) (h1 : x' ≫ Xo.s = sOf c (DualNumber S))
    (h2 : spMap (TrivSqZeroExt.fstHom S S S).toRingHom ≫ x' = y.x), ∃ Mx : HIx Dw (psiSet H) → S, ∀ (K : Type) [Field K] [Algebra c.F K] (ψ : S →ₐ[c.F] K) (y' : FrPt Xo c K),
      FrMap ψ y y' → GlobalTheory.FlagTan.IsKS (psiSet H) y' (spMap (dualMap ψ.toRingHom) ≫ x') (ψ ∘ Mx) := by sorry
