-- Prove2me | Theorems.hex_c4.hex_b1.Thm_GlobalTheory_CompanionTheory_NefKleiman_eventually_eval_neg_of_coeff_neg
-- name    : GlobalTheory.CompanionTheory.NefKleiman.eventually_eval_neg_of_coeff_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:56:20.122234+00:00
-- url     : https://prove2.me/theorems/c4b12b66-2451-592f-a236-91df36a015fe
-- title:
--   Nef Kleiman: eventually eval neg of coeff neg
-- statement:
--   The Nef Kleiman construction uses the eventually eval neg of coeff neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/NefEffectiveCones/EventuallyEvalNegOfCoeffNeg.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/NefEffectiveCones/EventuallyEvalNegOfCoeffNeg.lean#L16-L30

import Mathlib
import Definitions.hex_04.hex_72.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_NefEffectiveCones_NefPsEffUpTo
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_dd.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallySubsingletonCohAmplePsEff
import Definitions.hex_cd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowLeGlobalSectionsDimLineBundlePow
import Definitions.hex_e5.hex_c0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_NefEffectiveCones_EventuallyEvalNegOfCoeffNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
open GlobalTheory.CompanionTheory.NefKleiman
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NefKleiman

theorem GlobalTheory.CompanionTheory.NefKleiman.eventually_eval_neg_of_coeff_neg (q : Polynomial ℝ) (D : ℕ) (hdeg : q.natDegree ≤ D)
    (hc : q.coeff D < 0) : ∀ᶠ m : ℕ in atTop, q.eval (m : ℝ) < 0 := by sorry
