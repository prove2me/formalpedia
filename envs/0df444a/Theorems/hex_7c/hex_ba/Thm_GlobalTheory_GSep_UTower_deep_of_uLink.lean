-- Prove2me | Theorems.hex_7c.hex_ba.Thm_GlobalTheory_GSep_UTower_deep_of_uLink
-- name    : GlobalTheory.GSep.UTower.deep_of_uLink
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T01:14:37.371057+00:00
-- url     : https://prove2.me/theorems/7cba8fca-f40b-543b-8791-b4ad60d5be4f
-- title:
--   UTower: deep of u Link
-- statement:
--   The UTower construction uses the deep of u Link property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSystemUniversalUnitaryDeepTowers.lean#L59-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSystemUniversalUnitaryDeepTowers.lean#L59-L222

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_fe.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRatPointOfFiniteType
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalEndOfEighthPowerOfPolAVPullback
import Definitions.hex_27.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleSymmetryHypothesisOfPolAVPullback
import Definitions.hex_d0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisationModelFiniteExtension
import Definitions.hex_6b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArithBaseFiniteContainingRootOfUnity
import Definitions.hex_16.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8ThetaSetupGenericPointExists
import Definitions.hex_55.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SharpPolarizationPullbackStable
import Definitions.hex_37.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelNormalisationDedekind
import Definitions.hex_11.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProjOverOfIsFiniteOverProjectiveStatement
import Definitions.hex_e0.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealisedThetaSystemOfUniversalSectionBasisStatement
import Definitions.hex_b8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimePowerGaloisExtSymplecticLevelStatement
import Definitions.hex_6e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralClosureFiniteGaloisStableThetaRingStatement
import Definitions.hex_b6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticLevelExtendsNoetherianNormalDomainStatement
import Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationSectionBasisPullbackAffineStatement
import Definitions.hex_7f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaRealisationLabelsOfGrpPullbackStatement
import Definitions.hex_30.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaRealisationLabelPermOfRingEndoStatement
import Definitions.hex_c2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaRealisationLabelsInjectiveOfGrpPullbackStatement
import Definitions.hex_cd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFractionRingOfForallDiv
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_b1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSystemUniversalUnitaryDeepTowers
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.USep
noncomputable section
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.UTower

theorem GlobalTheory.GSep.UTower.deep_of_uLink : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H), 1 ≤ Dw.p + Dw.q → ∀ (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (C : UCompact Xo c), ∀ (X₁ : GlobalTheory.GSep.GSet) (act : 𝓞 E → (X₁.ρ.P.A ⟶ X₁.ρ.P.A)) (u : Sp (ratHull X₁.S.R) ⟶ Xo.XF c) (π : X₁.M.Z ⟶ C.Z), GlobalTheory.GSep.ULink C X₁ act u π → GlobalTheory.GSep.Deep X₁ act := by sorry
