-- Prove2me | Theorems.hex_83.hex_0c.Thm_AgnGaussTomo_uniform_projective_gradient_readout
-- name    : AgnGaussTomo.uniform_projective_gradient_readout
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-08T21:57:46.874285+00:00
-- url     : https://prove2.me/theorems/830cd2bf-1e95-5484-8c14-49afd23e4fed
-- title:
--   Bounded unbiased single-copy projective gradient readout at every local Bargmann center
-- statement:
--   There is an absolute constant $C>0$ such that, at every Bargmann parameter $\theta$ with $\lVert\theta\rVert\le 1/8$, a finite seeded projective measurement of one copy has a parameter-vector readout $g$ satisfying $\lVert g\rVert\le C(n+1)$ on every outcome and $\mathbb E_\rho[g]=\nabla f_\rho(\theta)$ for every $n$-mode state $\rho$. The outcome alphabet depends only on $n$ and is common to all centers. Both the measurement and readout depend only on the known center and system size.
--
--   This local generalization of Lemma 3.16 permits the successive measurements in Proposition 3.15 to be chosen at adaptive gradient-descent iterates in a fixed Bargmann chart. The construction uses the span of the reference vector and all tangent vectors, whose complex dimension is at most one plus the number of real parameters.
-- source:
--   Arulandu, Chen, Chen, Li and Ma, Finding Gaussian Structure in Bosonic States, arXiv:2610.06810, Lemma 3.16, Equations (37)–(40), and Proposition 3.15. The four-phase construction is applied to the reference and tangent subspace at a general local parameter.

import Mathlib
import Definitions.hex_ea.hex_0b.Def_AgnGaussTomo_IsSeededProjective
import Definitions.hex_63.hex_e9.Def_AgnGaussTomo_fobj

open AgnGaussTomo BosonicLearn MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

theorem AgnGaussTomo.uniform_projective_gradient_readout : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ∀ θ : Pspace n, ‖θ‖ ≤ 1/8 →
    ∃ (P : FockPOVM (Occupation (Fin n)) (Fin 4 × Fin ((1 + Fintype.card (PIdx n))+1)))
      (g : Fin 4 × Fin ((1 + Fintype.card (PIdx n))+1) → Pspace n),
      IsSeededProjective P ∧ (∀ o, ‖g o‖ ≤ C*(n+1)) ∧ ∀ ρ : State (Occupation (Fin n)),
        ∫ o, g o ∂(P.law ρ.coefficients) = gradient (fobj ρ.coefficients) θ := by sorry
