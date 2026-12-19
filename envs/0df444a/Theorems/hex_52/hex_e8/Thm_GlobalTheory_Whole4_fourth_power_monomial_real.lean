-- Prove2me | Theorems.hex_52.hex_e8.Thm_GlobalTheory_Whole4_fourth_power_monomial_real
-- name    : GlobalTheory.Whole4.fourth_power_monomial_real
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T14:02:19.101773+00:00
-- url     : https://prove2.me/theorems/52e892ae-424c-508a-8062-f87192b9be43
-- title:
--   Whole4: fourth power monomial real
-- statement:
--   The Whole4 construction uses the fourth power monomial real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourthPowerSumAtObjects.lean#L117-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourthPowerSumAtObjects.lean#L117-L126

import Mathlib
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_96.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasChainW
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_17.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainStatementOfPublishedInputsStatement
import Definitions.hex_93.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOfHasChainAtPrime
import Definitions.hex_c8.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TerminalChainOfPublishedInputsStatement
import Definitions.hex_51.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantChainOfPublishedInputsStatement
import Definitions.hex_b9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourthPowerSumAtObjects
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_c8.hex_a4.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_monomial
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_63.hex_f9.Thm_GlobalTheory_AmpleBig_IsLocalFn_monomial
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_Published_ArCalc_arMix
import Theorems.hex_4e.hex_5e.Thm_GlobalTheory_Published_CycleHeights_arMix
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Whole4
open Formalism.BasicNotions.DV GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison

theorem GlobalTheory.Whole4.fourth_power_monomial_real (hX : GlobalTheory.CovTop.HypothesesXH) (h2 : Hypotheses2) (hH : HypothesesH) (hRA : RegularAlteration) (hSW : ScholzeWeinsteinB)
    (hPD : PrismaticDieudonnePerfd) {D : D7} (O : Setup D) (hC : O.Core) (Sx : Finset ℕ) (R : ℝ) (hR : 2 ≤ R)
    (p : ℕ) (hp : p.Prime) (d : Rt D.what₂.Tau O.Y.N →₀ ℕ) (hd : d.degree = dimFl D.what₂.Tau O.Y.N - 1) (r : ℝ) :
    O.Y.arMix Sx R p ((X (Sum.inr (false, 2)) - X (Sum.inr (true, 2))) * tagDR D.what₂.Tau _ (monomial d r)) =
      -(Real.log p * ((p : ℝ) / ((p : ℝ) ^ 2 - 1)) * O.Y.chern (chLieA D _ O.Y.j 1 * monomial d r)) := by sorry
