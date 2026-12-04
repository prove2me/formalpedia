-- Prove2me | Theorems.hex_83.hex_3a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_comm_word_bound_6cb40f9cb977
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_comm_word_bound_6cb40f9cb977
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:05:07.5733+00:00
-- url     : https://prove2.me/theorems/833add61-8e4c-5caa-9862-8023c883cfd8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Nelson comm word bound 6cb40f9cb977: P2 M Global Theory Companion Theory Hypotheses  HCA Nelson comm word bound 6cb40f9cb977
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Nelson comm word bound 6cb40f9cb977 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Nelson comm word bound 6cb40f9cb977 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L60-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L60-L121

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_comm_word_bound_6cb40f9cb977 (X : Fin d → Module.End ℂ M) (c : Fin d → Fin d → Fin d → ℂ)
    (hc : ∀ i j, X i * X j - X j * X i = ∑ l, c i j l • X l) (V : Submodule ℂ M)
    (k : ℕ) (B γ : ℝ) (hB0 : 0 ≤ B)
    (hγ : ∀ j, ∑ i, ∑ m, 2 * ‖c i j m‖ ≤ γ)
    (hB : ∀ l : List (Fin d), l.length = k + 1 → ∀ u ∈ V, ‖(l.map X).prod u‖ ≤ B * ‖u‖) :
    ∀ (l p : List (Fin d)), p.length + l.length = k → ∀ u ∈ V,
      ‖((p.map X).prod * ((∑ i, X i * X i) * (l.map X).prod -
        (l.map X).prod * (∑ i, X i * X i))) u‖ ≤ l.length * γ * B * ‖u‖ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Nelson».«comm_word_bound» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_comm_word_bound_6cb40f9cb977
