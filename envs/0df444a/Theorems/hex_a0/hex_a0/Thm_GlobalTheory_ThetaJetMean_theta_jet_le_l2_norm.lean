-- Prove2me | Theorems.hex_a0.hex_a0.Thm_GlobalTheory_ThetaJetMean_theta_jet_le_l2_norm
-- name    : GlobalTheory.ThetaJetMean.theta_jet_le_l2_norm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:58:06.936411+00:00
-- url     : https://prove2.me/theorems/a0a0a85d-2a67-503e-8be9-153868c8c4a2
-- title:
--   Theta Jet Mean: theta jet le l2 norm
-- statement:
--   The Theta Jet Mean construction uses the theta jet le l2 norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaJetMeanL2Bound.lean#L240-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaJetMeanL2Bound.lean#L240-L267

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

theorem GlobalTheory.ThetaJetMean.theta_jet_le_l2_norm : ∀ (g n i : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ] (Hm : Matrix (Fin g) (Fin g) ℂ) (Ef : LinearMap.BilinForm ℤ Λ) (ρ : ℝ) (θ : (Fin g → ℂ) → ℂ) (Fd : Set (Fin g → ℂ)) (y : Fin g → ℂ), 1 ≤ n → Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤ → Hm.PosDef → (∀ a b : Λ, (Ef a b : ℝ) = (hermForm Hm a b).im) → Function.Bijective Ef → IsLeast {t | ∃ z ∈ Λ, z ≠ 0 ∧ t = √(hermForm Hm z z).re} ρ → Differentiable ℂ θ → (∀ (l : Λ) z, ‖θ (z + l)‖ ^ 2 * Real.exp (-(Real.pi * n * (hermForm Hm (z + l) (z + l)).re)) = ‖θ z‖ ^ 2 * Real.exp (-(Real.pi * n * (hermForm Hm z z).re))) → IsAddFundamentalDomain Λ Fd volume → ‖iteratedDeriv i (fun t : ℂ => θ (t • y)) 0‖ ^ 2 ≤ (jetBd g n i ρ * √(Real.pi * (hermForm Hm y y).re) ^ i) ^ 2 * ((∫ z in Fd, ‖θ z‖ ^ 2 * Real.exp (-(Real.pi * n * (hermForm Hm z z).re))) / (volume Fd).toReal) := by sorry
