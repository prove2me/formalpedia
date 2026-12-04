-- Prove2me | Theorems.hex_61.hex_65.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_word_growth_8f19104fd9e1
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_word_growth_8f19104fd9e1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:03:51.18183+00:00
-- url     : https://prove2.me/theorems/6165fefb-bdc0-5286-9f9e-9a264645bd0f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Nelson word growth 8f19104fd9e1: P2 M Global Theory Companion Theory Hypotheses  HCA Nelson word growth 8f19104fd9e1
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Nelson word growth 8f19104fd9e1 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Nelson word growth 8f19104fd9e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L287-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L287-L304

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_word_growth_8f19104fd9e1 : ∀ {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {d : ℕ} (X : Fin d → Module.End ℂ M) (c : Fin d → Fin d → Fin d → ℂ) (hc : ∀ i j, X i * X j - X j * X i = ∑ l, c i j l • X l) (a : ℝ) (ha : 0 ≤ a) (hs : ∀ i u v, |(⟪X i u, v⟫_ℂ + ⟪u, X i v⟫_ℂ).re| ≤ a * ‖u‖ * ‖v‖) (V : Submodule ℂ M) [FiniteDimensional ℂ V] (hV : ∀ u ∈ V, (∑ i, X i * X i) u ∈ V), ∃ C : ℝ, 0 < C ∧ ∀ (l : List (Fin d)), ∀ u ∈ V, ‖(l.map X).prod u‖ ≤ C ^ (l.length + 1) * l.length.factorial * ‖u‖ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Nelson».«word_growth» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_word_growth_8f19104fd9e1
