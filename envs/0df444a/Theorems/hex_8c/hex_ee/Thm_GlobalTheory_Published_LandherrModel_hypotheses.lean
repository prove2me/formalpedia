-- Prove2me | Theorems.hex_8c.hex_ee.Thm_GlobalTheory_Published_LandherrModel_hypotheses
-- name    : GlobalTheory.Published.LandherrModel.hypotheses
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:08:32.032736+00:00
-- url     : https://prove2.me/theorems/8ceedf8a-32c7-485f-aaaf-04d801fd9358
-- title:
--   Landherr Model: hypotheses
-- statement:
--   The Landherr Model construction uses the hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AdelicLattices₂/ThreeNeSqAddSq.lean#L55-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AdelicLattices₂/ThreeNeSqAddSq.lean#L55-L64

import Mathlib
import Definitions.hex_45.hex_86.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__AlgebraMapNormOfBasisOneSqrt_07cf76d090f2548e
import Definitions.hex_46.hex_3d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ThreeNeSqAddSq_1d50bb000ba911cd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix TensorProduct ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LandherrModel

theorem GlobalTheory.Published.LandherrModel.hypotheses :
    (∀ a b, cc ((1 : Matrix (Fin 2) (Fin 2) Qi) a b) = (1 : Matrix (Fin 2) (Fin 2) Qi) b a) ∧
    (∀ a b, cc (A a b) = A b a) ∧ (1 : Matrix (Fin 2) (Fin 2) Qi).det ≠ 0 ∧ A.det ≠ 0 ∧
    (∀ τ : Qi →+* ℂ, ∃ Q : Matrix (Fin 2) (Fin 2) ℂ, Q.det ≠ 0 ∧
      A.map τ = Qᵀ * (1 : Matrix (Fin 2) (Fin 2) Qi).map τ * Q.map conj) ∧
    ∃ x : Qi, (1 : Matrix (Fin 2) (Fin 2) Qi).det / A.det = x * cc x := by sorry
