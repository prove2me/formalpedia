-- Prove2me | Theorems.hex_84.hex_45.Thm_PositivityTheory_ThKW_SplitVacuumEigenvectors_exists_eigen_of_sep
-- name    : PositivityTheory.ThKW.SplitVacuumEigenvectors.exists_eigen_of_sep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:51:44.929035+00:00
-- url     : https://prove2.me/theorems/844535f3-16b2-51e9-9da4-35690f15f25d
-- title:
--   Split Vacuum Eigenvectors: exists eigen of sep
-- statement:
--   The Split Vacuum Eigenvectors construction uses the exists eigen of sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/SplitPlaceThetaFunctionVacuumConjugatePlace.lean#L14-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/SplitPlaceThetaFunctionVacuumConjugatePlace.lean#L14-L102

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulFix
import Definitions.hex_05.hex_6e.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilOrthogonalFiniteCover
import Definitions.hex_ca.hex_04.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SplitPlaceThetaFunctionVacuumConjugatePlace
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul
import Theorems.hex_71.hex_e8.Thm_GlobalTheory_SplitVacF_exists_eigen_of_sep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open MeasureTheory
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.SplitVacuumEigenvectors

theorem PositivityTheory.ThKW.SplitVacuumEigenvectors.exists_eigen_of_sep {Y V : Type} [AddCommGroup Y] [AddCommGroup V] [Module ℂ V]
    (ρ : Y → V →ₗ[ℂ] V) (hρ : ∀ a b w, ρ (a + b) w = ρ a (ρ b w))
    (Q : AddSubgroup Y) [Finite (Y ⧸ Q)] (v : V) (hv : v ≠ 0) (hQ : ∀ q ∈ Q, ρ q v = v)
    (X : Set (Y → ℂ)) (hmul : ∀ χ ∈ X, ∀ a b, χ (a + b) = χ a * χ b) (hQχ : ∀ χ ∈ X, ∀ q ∈ Q, χ q = 1)
    (hclos : ∀ χ ∈ X, ∀ χ' ∈ X, χ * χ' ∈ X) (hone : (1 : Y → ℂ) ∈ X)
    (hsep : ∀ y, y ∉ Q → ∃ χ ∈ X, χ y ≠ 1) :
    ∃ χ ∈ X, ∃ w ∈ Submodule.span ℂ (Set.range fun y => ρ y v), w ≠ 0 ∧ ∀ y, χ y • ρ y w = w := by sorry
