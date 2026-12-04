-- Prove2me | Theorems.hex_50.hex_a9.Thm_GlobalTheory_ThetaJetMean_ptwise
-- name    : GlobalTheory.ThetaJetMean.ptwise
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:58:09.154415+00:00
-- url     : https://prove2.me/theorems/50a9d996-aff5-5869-b7f8-a3d9881d0409
-- title:
--   Theta Jet Mean: ptwise
-- statement:
--   The Theta Jet Mean construction uses the ptwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaJetMeanL2Bound.lean#L95-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaJetMeanL2Bound.lean#L95-L238

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeGaussianBoundStatement
import Definitions.hex_2e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValueHolomorphicEllipsoidStatement
import Definitions.hex_7d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeHermitianEllipsoidStatement
import Definitions.hex_c1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeFundamentalDomainHermitianStatement
import Definitions.hex_3e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicIntegralLeFundamentalDomainStatement
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicContinuousIntegrableDomainStatement
import Definitions.hex_a3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianNormTriangleInequalityStatement
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaJetMeanL2Bound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ThetaJetMean

theorem GlobalTheory.ThetaJetMean.ptwise (g n : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ] (Hm : Matrix (Fin g) (Fin g) ℂ)
    (Ef : LinearMap.BilinForm ℤ Λ) (ρ : ℝ) (θ : (Fin g → ℂ) → ℂ) (Fd : Set (Fin g → ℂ)) (hn : 1 ≤ n)
    (hs : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) (hH : Hm.PosDef)
    (hE : ∀ a b : Λ, (Ef a b : ℝ) = (hermForm Hm a b).im) (hEb : Function.Bijective Ef)
    (hρ : IsLeast {t | ∃ z ∈ Λ, z ≠ 0 ∧ t = √(hermForm Hm z z).re} ρ) (hθ : Differentiable ℂ θ)
    (hper : ∀ (l : Λ) z, ‖θ (z + l)‖ ^ 2 * Real.exp (-(Real.pi * n * (hermForm Hm (z + l) (z + l)).re)) =
      ‖θ z‖ ^ 2 * Real.exp (-(Real.pi * n * (hermForm Hm z z).re)))
    (hFd : IsAddFundamentalDomain Λ Fd volume) (z0 : Fin g → ℂ) :
    ‖θ z0‖ ^ 2 * Real.exp (-(Real.pi * n * (hermForm Hm z0 z0).re)) ≤
      (√(Real.exp 1 * g.factorial) * max ((√Real.pi / 2 * ρ)⁻¹ ^ g) (√n ^ g)) ^ 2 *
      ((∫ z in Fd, ‖θ z‖ ^ 2 * Real.exp (-(Real.pi * n * (hermForm Hm z z).re))) / (volume Fd).toReal) := by sorry
