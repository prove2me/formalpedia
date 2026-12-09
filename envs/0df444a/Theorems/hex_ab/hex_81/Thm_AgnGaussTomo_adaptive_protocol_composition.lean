-- Prove2me | Theorems.hex_ab.hex_81.Thm_AgnGaussTomo_adaptive_protocol_composition
-- name    : AgnGaussTomo.adaptive_protocol_composition
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-09T01:29:04.578604+00:00
-- url     : https://prove2.me/theorems/ab810b1f-c7c3-50e3-875d-dadae553916f
-- title:
--   Composing adaptive single-copy measurement schemes with a countably selected continuation
-- statement:
--   An $L$-round adaptive measurement produces a transcript $x$. A measurable rule $i(x)\in\mathbb N$ selects one of a countable family of $M$-round adaptive measurements on further copies. There is a single $(L+M)$-round scheme with the following guarantee, simultaneously for every input and every choice of success predicates.
--
--   Suppose the first scheme satisfies $P$ with failure probability at most $\alpha$. For each $x$ satisfying $P$, suppose the selected scheme satisfies $Q_{i(x)}$ with failure probability at most $\beta$. If $0\le\alpha,\beta\le1$, the joint transcript satisfies both $P(x)$ and $Q_{i(x)}(y)$ with failure probability at most $\alpha+\beta$, where $y$ is its final $M$ outcomes. Each probability guarantee uses a measurable subset of the indicated success event, so $P$ and $Q_i$ may be arbitrary predicates.
-- source:
--   Auxiliary composition lemma for the adaptive measurement schemes in Arulandu, Chen, Chen, Li and Ma, Finding Gaussian Structure in Bosonic States, arXiv:2610.06810, Proposition 3.15 and Theorems 3.6 and 3.8. The composition statement is a general consequence of the recursive transcript law.

import Mathlib
import Definitions.hex_93.hex_6a.Def_AgnGaussTomo_Succeeds

open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

theorem AgnGaussTomo.adaptive_protocol_composition {n L M : ℕ} {O : Type} [MeasurableSpace O]
    (S : BosonicLearn.AdaptiveScheme n L O) (T : ℕ → BosonicLearn.AdaptiveScheme n M O)
    (idx : (Fin L → O) → ℕ) (hi : Measurable idx) :
    ∃ R : BosonicLearn.AdaptiveScheme n (L + M) O,
    ∀ (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
      (P : (Fin L → O) → Prop) (Q : ℕ → (Fin M → O) → Prop) (α β : ℝ),
      0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
      AgnGaussTomo.Succeeds S ρ P α →
      (∀ x, P x → AgnGaussTomo.Succeeds (T (idx x)) ρ (Q (idx x)) β) →
      AgnGaussTomo.Succeeds R ρ
        (fun x => P (fun i => x (Fin.castAdd M i)) ∧
          Q (idx (fun i => x (Fin.castAdd M i))) (fun j => x (Fin.natAdd L j))) (α + β) := by sorry
