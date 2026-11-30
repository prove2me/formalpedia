-- Prove2me | Theorems.hex_61.hex_90.Thm_GlobalTheory_parahoric_schwartz_mem_span_translates
-- name    : GlobalTheory.parahoric_schwartz_mem_span_translates
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:02:16.287312+00:00
-- url     : https://prove2.me/theorems/61909955-10b2-4ada-b2ac-1714856221bd
-- title:
--   Global Theory: parahoric schwartz mem span translates
-- statement:
--   The Global Theory construction uses the parahoric schwartz mem span translates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParahoricSchwartzVanishOffTranslates.lean#L55-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParahoricSchwartzVanishOffTranslates.lean#L55-L121

import Mathlib
import Definitions.hex_b0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesModUniformizerPowMatricesStatement
import Definitions.hex_6a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CongruenceInvariantConstOnFrameTranslateStatement
import Definitions.hex_77.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameTranslateLatticeCosetSubsetStatement
import Definitions.hex_36.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCosetTranslateMemOfCoverStatement
import Definitions.hex_97.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHyperplaneResidueOutsideTranslatesStatement
import Definitions.hex_39.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSchwartzVanishOffTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory

theorem GlobalTheory.parahoric_schwartz_mem_span_translates : ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K] (r t : ℕ) (ϖ : O), Irreducible ϖ → ∀ Φ : Matrix (Fin r ⊕ Fin t) (Fin r) K → ℂ, (∃ N : ℕ, (∀ x (z : Matrix (Fin r ⊕ Fin t) (Fin r) O), Φ (x + (ϖ ^ N • z).map (algebraMap O K)) = Φ x) ∧ ∀ x, Φ x ≠ 0 → ∃ z : Matrix (Fin r ⊕ Fin t) (Fin r) O, algebraMap O K (ϖ ^ N) • x = z.map (algebraMap O K)) → (∀ h : GL (Fin r ⊕ Fin t) O, (∀ a b, (h : Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) O) (Sum.inl a) (Sum.inl b) - (1 : Matrix (Fin r) (Fin r) O) a b ∈ Ideal.span {ϖ}) → (∀ a b, (h : Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) O) (Sum.inr a) (Sum.inl b) ∈ Ideal.span {ϖ}) → ∀ x : Matrix (Fin r ⊕ Fin t) (Fin r) K, Φ ((h : Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) O).map (algebraMap O K) * x) = Φ x) → (∀ a : Fin r → IsLocalRing.ResidueField O, a ≠ 0 → ∀ (lift : GL (Fin r) (IsLocalRing.ResidueField O) → Matrix (Fin r) (Fin r) O), (∀ g, (lift g).map (IsLocalRing.residue O) = (g : Matrix (Fin r) (Fin r) (IsLocalRing.ResidueField O))) → ∀ x : Matrix (Fin r ⊕ Fin t) (Fin r) K, ∑ᶠ g ∈ {g : GL (Fin r) (IsLocalRing.ResidueField O) | ∀ v, a ⬝ᵥ v = 0 → (g : Matrix (Fin r) (Fin r) (IsLocalRing.ResidueField O)).mulVec v = v}, Φ ((Matrix.fromBlocks (lift g) 0 0 (1 : Matrix (Fin t) (Fin t) O)).map (algebraMap O K) * x) = 0) → Φ ∈ Submodule.span ℂ {Ψ | ∃ g : GL (Fin r) K, Ψ = Set.indicator {x : Matrix (Fin r ⊕ Fin t) (Fin r) K | ∃ z : Matrix (Fin r ⊕ Fin t) (Fin r) O, x * (g : Matrix (Fin r) (Fin r) K) = (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) O) (0 : Matrix (Fin t) (Fin r) O) + ϖ • z).map (algebraMap O K)} (fun _ => (1 : ℂ))} := by sorry
