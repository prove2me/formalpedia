-- Prove2me | Theorems.hex_8c.hex_bb.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_exists_word_bound_2d84d3200294
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_exists_word_bound_2d84d3200294
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:05:34.03503+00:00
-- url     : https://prove2.me/theorems/8cbb5517-e997-551d-a7da-ac1120658e0e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Nelson exists word bound 2d84d3200294: P2 M Global Theory Companion Theory Hypotheses  HCA Nelson exists word bound 2d84d3200294
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Nelson exists word bound 2d84d3200294 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Nelson exists word bound 2d84d3200294 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L18-L27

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_exists_word_bound_2d84d3200294 (X : Fin d → Module.End ℂ M) (V : Submodule ℂ M)
    [FiniteDimensional ℂ V] (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l : List (Fin d), l.length = k → ∀ u ∈ V,
      ‖(l.map X).prod u‖ ≤ B * ‖u‖ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Nelson».«exists_word_bound» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_exists_word_bound_2d84d3200294
