-- Prove2me | Theorems.hex_9b.hex_3a.Thm_GlobalTheory_CompanionTheory_HcFinite_OneParam_iteratedDeriv_eq
-- name    : GlobalTheory.CompanionTheory.HcFinite.OneParam.iteratedDeriv_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:40:17.980191+00:00
-- url     : https://prove2.me/theorems/9b3a4eb5-f634-55a2-980d-302043dcf212
-- title:
--   One Param: iterated Deriv eq
-- statement:
--   The One Param construction uses the iterated Deriv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteCoefficientSpaceAnnihilatingPolynomial.lean#L87-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteCoefficientSpaceAnnihilatingPolynomial.lean#L87-L102

import Mathlib
import Definitions.hex_4d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IoInjective
import Definitions.hex_63.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOfCommute
import Definitions.hex_4e.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteCoefficientSpaceAnnihilatingPolynomial
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct Topology InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HcFinite GlobalTheory.CompanionTheory.HcFinite.OneParam

theorem GlobalTheory.CompanionTheory.HcFinite.OneParam.iteratedDeriv_eq {K W : Type} [Group K] [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ K W) (s : ℝ → K)
    (D : Module.End ℂ W)
    (hD : ∀ (L : Module.End ℂ W →ₗ[ℂ] ℂ) (t : ℝ), HasDerivAt (fun t => L (ρ (s t))) (L (ρ (s t) * D)) t) (j : ℕ) :
    ∀ L : Module.End ℂ W →ₗ[ℂ] ℂ, iteratedDeriv j (fun t => L (ρ (s t))) = fun t => L (ρ (s t) * D ^ j) := by sorry
