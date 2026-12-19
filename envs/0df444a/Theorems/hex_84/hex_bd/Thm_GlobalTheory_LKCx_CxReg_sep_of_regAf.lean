-- Prove2me | Theorems.hex_84.hex_bd.Thm_GlobalTheory_LKCx_CxReg_sep_of_regAf
-- name    : GlobalTheory.LKCx.CxReg.sep_of_regAf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T17:18:33.72298+00:00
-- url     : https://prove2.me/theorems/84bd0c45-06fd-5921-b5ee-360bb4fc76a4
-- title:
--   Cx Reg: sep of reg Af
-- statement:
--   The Cx Reg construction uses the sep of reg Af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSummandEqTermOfAOne.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSummandEqTermOfAOne.lean#L33-L38

import Mathlib
import Definitions.hex_50.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CxTotalEqFullSumIrrOfCxCountReg
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_b8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinpolyOfRegAfOfFixL
import Definitions.hex_62.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntOfDenLe
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalTermIntegralExpression
import Definitions.hex_c8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalTermRealTrivialisation
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToVInjective
import Definitions.hex_1b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumConjClasses
import Definitions.hex_60.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerOrbitSumConjugate
import Definitions.hex_b8.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairWeightInvariantFormGroupConjStatement
import Definitions.hex_28.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalSumAtPlaceDecomposition
import Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugacyClassPartEqWeightMulKottwitzPointSumStatement
import Definitions.hex_9a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairWeightSupportFiniteOfFiniteFixingStatement
import Definitions.hex_98.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteWeightedPairOrbitsOfFiniteWeightedFixedPoiStatement
import Definitions.hex_86.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableFormGroupElementFixesUniquePositiveLineStatement
import Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullSumRegroup
import Definitions.hex_20.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralTestFunctionFirst
import Definitions.hex_29.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralTestFunctionSecond
import Definitions.hex_64.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMarkedPairClassesDegreeOneTermNeZeroStatement
import Definitions.hex_89.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSummandEqTermOfAOne
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_f2.hex_f5.Thm_Formalism_FourierDecayAlt_P_FixedPointsGramVector_gram_herm
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_94.hex_cb.Thm_Formalism_L2_G_gram_herm
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_c9.hex_ce.Thm_Formalism_L2_SG_LocVol_LJP_herm
import Theorems.hex_8f.hex_a2.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_herm
import Theorems.hex_85.hex_14.Thm_Formalism_MainNotions_LocalOrbitGerms_grp
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_f0.hex_d4.Thm_GlobalTheory_AutFunCounterexample_gram_herm
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_0a.hex_ed.Thm_GlobalTheory_IsLatticeEmb_gram_herm
import Theorems.hex_e5.hex_cd.Thm_GlobalTheory_UPel_HT_Datum_gram_herm
import Theorems.hex_78.hex_ea.Thm_PI_TermsAtPtFiniteW_HeisW_hsym
import Theorems.hex_a6.hex_8a.Thm_PI_TwNormLat_W_herm
import Theorems.hex_a0.hex_e8.Thm_PI_UnitaryGroupMassFormula_FlagGramNonneg_herm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKCx GlobalTheory.LKCx.CxReg
open GlobalTheory.LKCx.Regroup
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKCx.CxReg.sep_of_regAf (G : HTGroup p) (v : InfinitePlace G.F) (hv : sigPosH (G.gram_herm v) = 1) (f : G.GAf → ℂ)
    (hreg : ∀ g, f g ≠ 0 → RegAf G g) (β : G.Cˣ) (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ)
    (hx : Triv G (AfP p) β x t) (hsym : sh G β = β) (hR : ∃ z : (ℝ ⊗[ℚ] G.C)ˣ, Triv G ℝ β z 1) :
    (∀ (y : grp G β) (h : G.GAf), f (h⁻¹ * toAfF G β x t hx y * h) ≠ 0 → (∃ z : Fin G.n → ℂ, 0 < (star z ⬝ᵥ (herm G v β *ᵥ z)).re ∧ FixL G v β y z) → (minpoly G.F (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)).natDegree = G.n ∧ (minpoly G.F (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)).Separable) := by sorry
