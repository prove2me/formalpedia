-- Prove2me | Theorems.hex_5e.hex_ba.Thm_GlobalTheory_CompanionTheory_GL2Factorization_integrable_mIwR_of_product_bound
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.integrable_mIwR_of_product_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:50:58.161714+00:00
-- url     : https://prove2.me/theorems/5ebac68b-28ba-5ae8-b123-8cddcff72d36
-- title:
--   GL2 Factorization: integrable m Iw R of product bound
-- statement:
--   The GL2 Factorization construction uses the integrable m Iw R of product bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableIwasawaRealOfDecay.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableIwasawaRealOfDecay.lean#L18-L33

import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_b7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightUnits
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_c5.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIwasawaRealOfDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization

theorem GlobalTheory.CompanionTheory.GL2Factorization.integrable_mIwR_of_product_bound :
    ∀ (F : ℝˣ × ℝˣ × ℝ → ℂ) (C p q N : ℝ), AEStronglyMeasurable F GL2LocalData.mIwR → 0 < p → 0 < q → p < N → q < N → (∀ (a b : ℝˣ) (θ : ℝ), ‖F (a, b, θ)‖ ≤ C * (|(a : ℝ)| ^ p * (1 + |(a : ℝ)|) ^ (-N)) * (|(b : ℝ)| ^ q * (1 + |(b : ℝ)|) ^ (-N))) → Integrable F GL2LocalData.mIwR := by sorry
