-- Prove2me | Theorems.hex_50.hex_87.Thm_GlobalTheory_SeeSaw_integral_eq_classSum
-- name    : GlobalTheory.SeeSaw.integral_eq_classSum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:23:38.278654+00:00
-- url     : https://prove2.me/theorems/50873029-330f-58d0-b42a-e477dcdea83d
-- title:
--   See Saw: integral eq class Sum
-- statement:
--   The See Saw construction uses the integral eq class Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsCompactGinfCOfOntoUni.lean#L83-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsCompactGinfCOfOntoUni.lean#L83-L191

import Mathlib
import Definitions.hex_a4.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StabOrd
import Definitions.hex_7e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFundamentalDomainEqSumDoubleCosetAvg
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_20.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralRealUnitaryHaarEqProdUpqHaar
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_67.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqBase
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCompactGinfCOfOntoUni
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.KJInf Formalism.L2.Forms GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw

theorem GlobalTheory.SeeSaw.integral_eq_classSum : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (B : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ), IsInfFam θ → OntoUni (fun k : GinfC V => inB θ V B k.1) → BorelSpace (GinfC V) ∧ CompactSpace (GinfC V) ∧ (∀ g ∈ GfC V, ∀ k ∈ GinfC V, g * k = k * g) ∧ ∃ ν : Measure (GinfC V), IsProbabilityMeasure ν ∧ ν.IsMulLeftInvariant ∧ ∀ (v : Vol V) (U : Subgroup (GA D V)) (cl : Type) [Fintype cl] (h : cl → GA D V), IsReps V U h → 0 < volLev v U ∧ (∀ a, 0 < stabOrd U (h a)) ∧ ∀ Φ : GA D V → ℂ, Continuous Φ → (∀ γ ∈ GQ V, ∀ g, Φ (γ * g) = Φ g) → (∀ κ ∈ U, ∀ g, Φ (g * κ) = Φ g) → ∫ g in v.𝓕, Φ g ∂v.μ = (volLev v U : ℂ) * ∑ a, ((stabOrd U (h a) : ℕ) : ℂ)⁻¹ * ∫ k, Φ (h a * k.1) ∂ν := by sorry
