-- Prove2me | Theorems.hex_94.hex_e5.Thm_GlobalTheory_CompanionTheory_TateR_tate_zeta_product
-- name    : GlobalTheory.CompanionTheory.TateR.tate_zeta_product
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:08:59.419721+00:00
-- url     : https://prove2.me/theorems/94e54b63-fc53-5a39-a859-d84086d3ef16
-- title:
--   Tate R: tate zeta product
-- statement:
--   The Tate R construction uses the tate zeta product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealTateLocalFactor.lean#L39-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealTateLocalFactor.lean#L39-L76

import Mathlib
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_3d.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegralStatement
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_86.hex_26.Def_GroundTheory_GlobalFields_TateThesis_Gaussian
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_0d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealTateLocalFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateR

theorem GlobalTheory.CompanionTheory.TateR.tate_zeta_product (F G : ℝ → ℂ) (e : Bool) (s : ℂ)
    (hF : Integrable (fun a : ℝˣ => F a * chR e (1 - s) a) mulR)
    (hG : Integrable (fun a : ℝˣ => G a * chR e s a) mulR) :
    z1 F e (1 - s) * z1 G e s = ∫ t : ℝˣ, chR e (1 - s) t * (∫ x : ℝ, G x * F (t * x)) ∂mulR := by sorry
