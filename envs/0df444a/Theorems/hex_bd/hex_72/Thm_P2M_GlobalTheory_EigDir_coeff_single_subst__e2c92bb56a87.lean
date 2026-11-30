-- Prove2me | Theorems.hex_bd.hex_72.Thm_P2M_GlobalTheory_EigDir_coeff_single_subst__e2c92bb56a87
-- name    : P2M_GlobalTheory_EigDir_coeff_single_subst__e2c92bb56a87
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:43:13.885091+00:00
-- url     : https://prove2.me/theorems/bd723d16-0aa4-55e1-acbe-b1db0a83292c
-- title:
--   P2 M Global Theory Eig Dir coeff single subst  e2c92bb56a87: P2 M Global Theory Eig Dir coeff single subst  e2c92bb56a87
-- statement:
--   The P2 M Global Theory Eig Dir coeff single subst  e2c92bb56a87 construction uses the P2 M Global Theory Eig Dir coeff single subst  e2c92bb56a87 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartDirectionsAreEigenvectors.lean#L114-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartDirectionsAreEigenvectors.lean#L114-L118

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_90.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CoeffSingleLawAdd
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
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
open GlobalTheory GlobalTheory.EigDir
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.FrameTangent
variable {S : Type} [CommRing S] {d : ℕ}
open MvPowerSeries

theorem P2M_GlobalTheory_EigDir_coeff_single_subst__e2c92bb56a87 {σ τ : Type} [Fintype σ]
    (a : σ → MvPowerSeries τ S) (ha : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ S) (t : τ) :
    coeff (Finsupp.single t 1) (subst a f) =
      ∑ s, coeff (Finsupp.single s 1) f * coeff (Finsupp.single t 1) (a s) := by sorry

alias «GlobalTheory».«EigDir».«coeff_single_subst'» := P2M_GlobalTheory_EigDir_coeff_single_subst__e2c92bb56a87
