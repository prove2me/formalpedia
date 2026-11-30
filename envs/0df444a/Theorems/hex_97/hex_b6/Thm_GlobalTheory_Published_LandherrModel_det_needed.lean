-- Prove2me | Theorems.hex_97.hex_b6.Thm_GlobalTheory_Published_LandherrModel_det_needed
-- name    : GlobalTheory.Published.LandherrModel.det_needed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:08:00.89253+00:00
-- url     : https://prove2.me/theorems/97b65b23-3014-5e85-a164-b6b7240e934e
-- title:
--   Landherr Model: det needed
-- statement:
--   The Landherr Model construction uses the det needed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AdelicLattices₂/ThreeNeSqAddSq.lean#L122-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AdelicLattices₂/ThreeNeSqAddSq.lean#L122-L137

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

theorem GlobalTheory.Published.LandherrModel.det_needed :
    (∀ τ : Qi →+* ℂ, ∃ Q : Matrix (Fin 1) (Fin 1) ℂ, Q.det ≠ 0 ∧
      (!![3] : Matrix (Fin 1) (Fin 1) Qi).map τ =
        Qᵀ * (!![1] : Matrix (Fin 1) (Fin 1) Qi).map τ * Q.map conj) ∧
    ¬ ∃ P : Matrix (Fin 1) (Fin 1) Qi, P.det ≠ 0 ∧
      (!![3] : Matrix (Fin 1) (Fin 1) Qi) = Pᵀ * !![1] * P.map cc := by sorry
