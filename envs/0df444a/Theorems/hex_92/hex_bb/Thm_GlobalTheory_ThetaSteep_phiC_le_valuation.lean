-- Prove2me | Theorems.hex_92.hex_bb.Thm_GlobalTheory_ThetaSteep_phiC_le_valuation
-- name    : GlobalTheory.ThetaSteep.phiC_le_valuation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:55:56.551467+00:00
-- url     : https://prove2.me/theorems/92bbfd15-47e7-5edd-b3e4-52f399e57090
-- title:
--   Theta Steep: phi C le valuation
-- statement:
--   The Theta Steep construction uses the phi C le valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroSectionWeightBound.lean#L36-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroSectionWeightBound.lean#L36-L107

import Mathlib
import Definitions.hex_8b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiAt
import Definitions.hex_9b.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsTauZeroNonzeroAll
import Definitions.hex_57.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionValuationBoundsDifferent
import Definitions.hex_76.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdConjDifferentEqZero
import Definitions.hex_98.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitSectionThetaKeyRuleWeightFour
import Definitions.hex_62.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CardMulPhiLeValuationProductForm
import Definitions.hex_75.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_IntegralThetaSectionExistsAndBaseChange
import Definitions.hex_a1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSectionIntegralFrameStatement
import Definitions.hex_87.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformizationLawsOfGoodDeepCover
import Definitions.hex_90.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsExtendVanishCompactifiedFlagSpaceStatement
import Definitions.hex_18.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanBdLeSpace
import Definitions.hex_8e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagSpaceComponentSmoothProjectiveConnected
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueLbIsoPullEqOfCoheightLeOne
import Definitions.hex_fc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFrameChangeDiagonalUnitsIntegralFrameStatement
import Definitions.hex_68.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentredPointPhiPositiveStatement
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostBoundHolds
import Definitions.hex_33.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroSectionWeightBound
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaSteep
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open GlobalTheory.ThetaConst
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.ThetaSteep.phiC_le_valuation (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Geo.Tor.Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V]
    [hcpl : IsAdicComplete (maximalIdeal V) V] [Algebra c.F (FractionRing V)] (y : FrPt Xo c (FractionRing V))
    (G : SAB H (Sp V)) (S : IntSec Xo V y.x y.s G) (P : PELUnif (maximalIdeal V) G) (ϖ : V) (hϖ : Irreducible ϖ)
    (Q : P.D.toPre.X → ℤ) (hQ : QForm.IsQ P.D.toPre ϖ Q) (hQ0 : ∀ a, 0 ≤ Q a) (cj : E → E)
    (hcj : ∀ a, cj a = IsCMField.complexConj E a) (β : Formalism.MainNotions.ModuliIntegralCharts.SymB cj P.D.toPre.X)
    (hβ : ∀ a, (β : _ →ₗ[ℤ] _ →ₗ[ℤ] ℝ) a a = 2 * (Q a : ℝ)) (R : ℕ) (hR : Odd R) (hR1 : 1 < R) (J : Type) [Fintype J] (n : ℕ)
    (cf : J → ℤ) (xs : J → Fin n → LatMod Dw (R ^ 4)) (val : FractionRing V) (hsp : GlobalTheory.EtaAn.Spans xs)
    (hval : TauValAt Xo c R cf xs y val) (hne : val ≠ 0) :
    Formalism.MainNotions.ModuliIntegralCharts.phiC cj β / (R : ℝ) ^ 4 ≤ (vV V val : ℝ) := by sorry
