-- Prove2me | Theorems.hex_82.hex_6f.Thm_GlobalTheory_eventually_subsingleton_coh_ample_psEff
-- name    : GlobalTheory.eventually_subsingleton_coh_ample_psEff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:37:06.560477+00:00
-- url     : https://prove2.me/theorems/826f3921-7f7f-5a3f-b2ce-4830997f9f30
-- title:
--   Global Theory: eventually subsingleton coh ample ps Eff
-- statement:
--   The Global Theory construction uses the eventually subsingleton coh ample ps Eff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EventuallySubsingletonCohAmplePsEff.lean#L66-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EventuallySubsingletonCohAmplePsEff.lean#L66-L88

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_4f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistConeVanishing
import Definitions.hex_2a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPowerHigherCohomVanishingPullbackIffPushfStatement
import Definitions.hex_91.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPowerVanishingInductionBySectionSqTensorStatement
import Definitions.hex_32.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemSupportKerMulSectionOfNonvanishingStatement
import Definitions.hex_36.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSubsingletonCohTwistTensLbPowStatement
import Definitions.hex_5c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SupportPushforwardSubsetImageOfIsClosedImmersionStatement
import Definitions.hex_dd.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallySubsingletonCohAmplePsEff
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
open GlobalTheory

theorem GlobalTheory.eventually_subsingleton_coh_ample_psEff : ∀ (k : Type) [Field k] (X : Scheme.{0}) (f : X ⟶ Sp k), IsProjOver f → ∀ A N : LB X, IsAmpleLB A → N.IsLB → (∀ Z : Closeds X, IsIrreducible (Z : Set X) → IsPsEff (N.pull (redι Z))) → ∀ F : X.Modules, IsFiniteQC F → ∃ j₀ : ℕ, ∀ j m : ℕ, j₀ ≤ j → m ≤ j → ∀ p, 0 < p → Subsingleton (coh (twist F (tens (lbPow A j) (lbPow N m))) p) := by sorry
