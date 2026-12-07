-- Prove2me | Theorems.hex_52.hex_dd.Thm_GlobalTheory_ArchUniq_rapidDecay_omega_of_invariant
-- name    : GlobalTheory.ArchUniq.rapidDecay_omega_of_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:07:38.079158+00:00
-- url     : https://prove2.me/theorems/52dd6d89-b7fc-5dcb-a02c-0eab03de7bfa
-- title:
--   Arch Uniq: rapid Decay omega of invariant
-- statement:
--   The Arch Uniq construction uses the rapid Decay omega of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerInvariantOperatorBound.lean#L10-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerInvariantOperatorBound.lean#L10-L145

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_a9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerTranslationSeminormBoundStatement
import Definitions.hex_1f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSmallTranslationContinuityStatement
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantOperatorTranslateStatement
import Definitions.hex_07.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantOperatorBound
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
open GlobalTheory GlobalTheory.ArchUniq

theorem GlobalTheory.ArchUniq.rapidDecay_omega_of_invariant {V V₁ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] (P : V → V → ℝ)
    (hP : IsPairing P) (T : SchwartzMap V ℂ →L[ℂ] SchwartzMap V₁ ℂ) {ι : Type} [Fintype ι]
    (U : ι → V × V)
    (hU : ∀ (j : ι) (s : ℝ) (f g : SchwartzMap V ℂ), ⇑g = schrF P (s • U j) ⇑f → T g = T f)
    (a n : ℕ) : ∃ M : ℕ, ∀ N : ℕ, ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), ∀ (w : V × V)
      (h g : SchwartzMap V ℂ), ⇑g = schrF P w ⇑h →
      (1 + ∑ j, |omega P w (U j)|) ^ N * SchwartzMap.seminorm ℂ a n (T g) ≤
        C * (1 + ‖w‖) ^ M * (s.sup (schwartzSeminormFamily ℂ V ℂ)) h := by sorry
