-- Prove2me | Theorems.hex_d5.hex_1b.Thm_GlobalTheory_T_schrodinger_invariant_operator_bound
-- name    : GlobalTheory.T.schrodinger_invariant_operator_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:09:16.329673+00:00
-- url     : https://prove2.me/theorems/d51be01f-b06b-5644-b95f-5803e0a25569
-- title:
--   T: schrodinger invariant operator bound
-- statement:
--   The T construction uses the schrodinger invariant operator bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerInvariantOperatorBoundStatement.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerInvariantOperatorBoundStatement.lean#L8-L16

import Mathlib
import Definitions.hex_07.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantOperatorBound
import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_04.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantOperatorBoundStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schrodinger_invariant_operator_bound : ∀ {V V₁ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] (P : V → V → ℝ), GlobalTheory.ArchUniq.IsPairing P →
    ∀ (T : SchwartzMap V ℂ →L[ℂ] SchwartzMap V₁ ℂ) {ι : Type} [Fintype ι] (U : ι → V × V),
    (∀ (j : ι) (s : ℝ) (f g : SchwartzMap V ℂ), ⇑g = GlobalTheory.ArchUniq.schrF P (s • U j) ⇑f → T g = T f) →
    ∀ (a n : ℕ), ∃ M : ℕ, ∀ N : ℕ, ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), ∀ (w : V × V) (h g : SchwartzMap V ℂ),
      ⇑g = GlobalTheory.ArchUniq.schrF P w ⇑h →
      (1 + ∑ j, |GlobalTheory.ArchUniq.omega P w (U j)|) ^ N * SchwartzMap.seminorm ℂ a n (T g) ≤
        C * (1 + ‖w‖) ^ M * (s.sup (schwartzSeminormFamily ℂ V ℂ)) h := by sorry
