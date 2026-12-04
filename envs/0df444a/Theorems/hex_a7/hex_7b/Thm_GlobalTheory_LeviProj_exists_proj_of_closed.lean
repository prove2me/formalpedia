-- Prove2me | Theorems.hex_a7.hex_7b.Thm_GlobalTheory_LeviProj_exists_proj_of_closed
-- name    : GlobalTheory.LeviProj.exists_proj_of_closed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:47:14.304341+00:00
-- url     : https://prove2.me/theorems/a77ba9e1-9ffe-5e1a-b083-286e053a76ba
-- title:
--   Levi Proj: exists proj of closed
-- statement:
--   The Levi Proj construction uses the exists proj of closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicProjectionToLevi.lean#L9-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicProjectionToLevi.lean#L9-L59

import Mathlib
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_7d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProjectionToLevi
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.LeviProj

theorem GlobalTheory.LeviProj.exists_proj_of_closed {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] (P N M A : Subgroup G) (cP : IsClosed (P : Set G))
    (cN : IsClosed (N : Set G)) (cM : IsClosed (M : Set G)) (cA : IsClosed (A : Set G)) (hN : N ≤ P) (hM : M ≤ P)
    (hA : A ≤ P) (norm : ∀ p ∈ P, ∀ u ∈ N, p * u * p⁻¹ ∈ N) (comm : ∀ m ∈ M, ∀ t ∈ A, m * t = t * m)
    (inj : ∀ m ∈ M, ∀ t ∈ A, m * t ∈ N → m = 1 ∧ t = 1)
    (surj : ∀ p ∈ P, ∃ u ∈ N, ∃ m ∈ M, ∃ t ∈ A, p = u * m * t) :
    ∃ μ : G → G, ContinuousOn μ (P : Set G) ∧ (∀ p ∈ P, μ p ∈ M) ∧ (∀ p ∈ P, ∀ q ∈ P, μ (p * q) = μ p * μ q) ∧
      ∀ u ∈ N, ∀ m ∈ M, ∀ t ∈ A, μ (u * m * t) = m := by sorry
