-- Prove2me | Theorems.hex_9b.hex_76.Thm_GlobalTheory_T_jet_evaluation_power_series
-- name    : GlobalTheory.T.jet_evaluation_power_series
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T14:49:07.815753+00:00
-- url     : https://prove2.me/theorems/9b764a86-15c7-540b-8872-b72b45d35f5a
-- title:
--   T: jet evaluation power series
-- statement:
--   The T construction uses the jet evaluation power series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetEvaluationPowerSeriesStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetEvaluationPowerSeriesStatement.lean#L14-L15

import Mathlib
import Definitions.hex_e3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetEvaluationPowerSeries
import Mathlib
import Definitions.hex_25.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RosLevel
import Definitions.hex_d9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetEvaluationPowerSeriesStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_d8.hex_1a.Thm_GlobalTheory_ModelSum_HasModel_sum
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c1.hex_5c.Thm_GlobalTheory_ThetaModelGroup_RegAt_sum
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_94.hex_49.Thm_GlobalTheory_ZH_FrameNorm_Reg_sum
import Theorems.hex_46.hex_40.Thm_GlobalTheory_ZH_PowSec_Reg_sum
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR (pGl fGl)
open Formalism.L2.Pj GlobalTheory.RayEv GlobalTheory.FormalPoint GlobalTheory.AdicColimit GlobalTheory.RayEv.Transport
open GlobalTheory.TorusInvariance (wVal)
open GlobalTheory.EndRosati (push)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jet_evaluation_power_series : ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] (R : Type) [CommRing R] (I : Ideal R), I.FG → ∀ f : R →+* C, (∀ r, ‖f r‖ ≤ 1) → (∀ r ∈ I, ‖f r‖ < 1) → ∀ (W : Type) [CommRing W] [Algebra R W] [Module.Finite R W] (ρ : Type) [Fintype ρ] [DecidableEq ρ] (m : ℕ) (κ : W →+* Jet C ρ m), (∀ r, κ (algebraMap R W r) = algebraMap C (Jet C ρ m) (f r)) → ∀ (X : Type) (s : W) (t : X → W), (∀ e : ℕ, ∃ S : Finset X, (∀ α ∉ S, t α ∈ I.map (algebraMap R W) ^ (e + 1)) ∧ s - ∑ α ∈ S, t α ∈ I.map (algebraMap R W) ^ (e + 1)) → ∀ (u : Jet C ρ m) (g : X → MvPowerSeries ρ C), (∀ α, psJet m (g α) = u * κ (t α)) → (∀ n : ρ →₀ ℕ, (n.sum fun _ k => k) ≤ m → Summable fun α => MvPowerSeries.coeff n (g α)) ∧ ∀ g₀ : MvPowerSeries ρ C, (∀ n : ρ →₀ ℕ, (n.sum fun _ k => k) ≤ m → HasSum (fun α => MvPowerSeries.coeff n (g α)) (MvPowerSeries.coeff n g₀)) → psJet m g₀ = u * κ s := by sorry
