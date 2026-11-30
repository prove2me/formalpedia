-- Prove2me | Theorems.hex_5d.hex_92.Thm_GlobalTheory_Published_DiscreteBranchingUpq_occ
-- name    : GlobalTheory.Published.DiscreteBranchingUpq.occ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:57:49.994036+00:00
-- url     : https://prove2.me/theorems/5d9264c3-27de-5304-8319-d910de71c8f0
-- title:
--   Discrete Branching Upq: occ
-- statement:
--   The Discrete Branching Upq construction uses the occ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/DiscreteBranchingUpq.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/DiscreteBranchingUpq.lean#L23-L29

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Published
open GlobalTheory.SepReal

theorem GlobalTheory.Published.DiscreteBranchingUpq.occ (h : DiscreteBranchingUpq) :
    ∀ (n : ℕ) (e : Option (Fin n) ≃ Fin (n + 1)) (ε : Fin (n + 1) → Bool) (lam : Fin (n + 1) → ℝ) (ε' : Fin n → Bool) (mu : Fin n → ℝ),
    1 ≤ n → Signs e ε ε' → IsHCParam lam → IsHCParam mu → Interlaced ε lam ε' mu →
    ∀ (H H' : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
      (π : Mat (n + 1) → (H →L[ℂ] H)) (σ : Mat n → (H' →L[ℂ] H')), IsDS ε lam π → IsDS ε' mu σ → ∃ j P, IsProj e ε' π σ j P := by sorry
