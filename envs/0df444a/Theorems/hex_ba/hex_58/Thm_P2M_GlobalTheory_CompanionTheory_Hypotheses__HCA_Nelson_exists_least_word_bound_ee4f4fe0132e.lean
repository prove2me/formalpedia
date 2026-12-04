-- Prove2me | Theorems.hex_ba.hex_58.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_exists_least_word_bound_ee4f4fe0132e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_exists_least_word_bound_ee4f4fe0132e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:05:38.459502+00:00
-- url     : https://prove2.me/theorems/ba586a41-029d-5110-b679-f7e4efff0342
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Nelson exists least word bound ee4f4fe0132e: P2 M Global Theory Companion Theory Hypotheses  HCA Nelson exists least word bound ee4f4fe0132e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Nelson exists least word bound ee4f4fe0132e construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Nelson exists least word bound ee4f4fe0132e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L29-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L29-L46

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_35.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NelsonExistsWordGrowthConstant
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {d : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_exists_least_word_bound_ee4f4fe0132e (X : Fin d → Module.End ℂ M) (V : Submodule ℂ M)
    [FiniteDimensional ℂ V] (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ l : List (Fin d), l.length = k → ∀ u ∈ V,
      ‖(l.map X).prod u‖ ≤ B * ‖u‖) ∧
      ∀ B' : ℝ, 0 ≤ B' → (∀ l : List (Fin d), l.length = k → ∀ u ∈ V,
        ‖(l.map X).prod u‖ ≤ B' * ‖u‖) → B ≤ B' := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Nelson».«exists_least_word_bound» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_exists_least_word_bound_ee4f4fe0132e
