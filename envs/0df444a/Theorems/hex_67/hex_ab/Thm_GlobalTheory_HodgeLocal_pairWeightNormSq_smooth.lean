-- Prove2me | Theorems.hex_67.hex_ab.Thm_GlobalTheory_HodgeLocal_pairWeightNormSq_smooth
-- name    : GlobalTheory.HodgeLocal.pairWeightNormSq_smooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:35:17.253534+00:00
-- url     : https://prove2.me/theorems/67ab03ac-4967-58af-8040-7929974f475d
-- title:
--   Hodge Local: pair Weight Norm Sq smooth
-- statement:
--   The Hodge Local construction uses the pair Weight Norm Sq smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorGeneratorDominantRoot.lean#L97-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorGeneratorDominantRoot.lean#L97-L115

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_07.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureAllFormula
import Definitions.hex_e1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExponentsGeneratingDivisorAtPointStatement
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorGeneratorDominantRoot
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.AnForm.M GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam
open Filter Topology
open GlobalTheory GlobalTheory.HodgeLocal

theorem GlobalTheory.HodgeLocal.pairWeightNormSq_smooth : ∀ (n : ℕ) (ι : Type) [Fintype ι] (T : Type) [Fintype T] (p q : T → ℕ) (U : Set (ι → ℂ))
    (ψ : ∀ τ, (ι → ℂ) → Matrix (Fin (q τ) ⊕ Fin (p τ)) (Fin (q τ) ⊕ Fin (p τ)) ℂ) (a b : T → ℝ)
    (Y : Set (Fin n → ℂ)) (π : (Fin n → ℂ) → ι → ℂ)
    (AW : ∀ τ, (Fin n → ℂ) → Matrix (Fin (p τ)) (Fin (p τ)) ℂ)
    (Aω : ∀ τ, (Fin n → ℂ) → Matrix (Fin (q τ)) (Fin (q τ)) ℂ) (lam : ∀ τ, Fin (p τ + q τ) → ℝ) (y : Fin n → ℂ),
    (∀ τ, GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram.IsHodgeFrame U (ψ τ)) → (∀ τ, 0 < a τ) → (∀ τ, 0 < b τ) →
    (∀ τ, GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram.IsFlagFamily Y U π (AW τ)) → (∀ τ, GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram.IsFlagFamily Y U π (Aω τ)) → y ∈ Y →
    ContDiffAt ℝ 2 (GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram.pairWeightNormSq (fun τ x => (a τ : ℂ) • GlobalTheory.HermFrame.quotGram (ψ τ x))
        (fun τ x => (b τ : ℂ) • -GlobalTheory.HermFrame.subGram (ψ τ x)) π AW Aω lam) y ∧
      0 < GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram.pairWeightNormSq (fun τ x => (a τ : ℂ) • GlobalTheory.HermFrame.quotGram (ψ τ x))
        (fun τ x => (b τ : ℂ) • -GlobalTheory.HermFrame.subGram (ψ τ x)) π AW Aω lam y := by sorry
