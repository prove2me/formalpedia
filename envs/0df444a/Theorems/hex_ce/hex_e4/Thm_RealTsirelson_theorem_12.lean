-- Prove2me | Theorems.hex_ce.hex_e4.Thm_RealTsirelson_theorem_12
-- name    : RealTsirelson.theorem_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:07.813939+00:00
-- url     : https://prove2.me/theorems/cee4258b-f368-5ef0-a22e-316b456df8fc
-- title:
--   Theorem 12 — the five finite-dimensional correlation sets coincide
-- statement:
--   **Theorem 12.** For all finite sets of settings $X,Y$ and outcomes $A,B$, with Hilbert-space dimension finite but unbounded, all five notions of separated quantum measurements give the same set of behaviours:
--   $$C^{\rm fin}_{R\text{-tensor},\mathbb R}=C^{\rm fin}_{{\rm tensor},\mathbb R}=C^{\rm fin}_{{\rm commuting},\mathbb R}=C^{\rm fin}_{\rm tensor}=C^{\rm fin}_{\rm commuting}.\quad(109)$$
--
--   Differences from the source:
--   - encoding: probabilities $\operatorname{Tr}[\rho\,\cdot\,]$ of complex models → $\operatorname{Re}\operatorname{Tr}[\rho\,\cdot\,]$; reason: the trace of a state times an effect (or a product of commuting effects) is real; no value changes
--   - encoding: arbitrary finite-dimensional Hilbert spaces, dimension finite but unbounded → spaces $\mathbb C^d$, $\mathbb R^d$ indexed by `Fin d` for every $d\in\mathbb N$ (an existential over all dimensions); reason: every finite-dimensional Hilbert space is isometric to $\mathbb K^d$
--   - reading: real dimensions assumed even ($2d$) "for representational simplicity" (p. 15) → the real tensor-product and commuting sets range over all finite dimensions; reason: p. 15 states that this is a convention; padding a real model with an orthogonal direction on which every effect acts as $1$ or $0$ and the state vanishes keeps its behaviour, so the sets are the same
--   - reading: R-product behaviours $\operatorname{Tr}[\sigma(\tilde A\otimes_R\tilde B)]$ for "all possible dimensions, states, and pairs of POVMs" (p. 16) → real state $\sigma$ with $\operatorname{Tr}[\sigma P_{AB}]=1$ (Eq. (76)), no conditions (77); reason: Eqs. (75)–(76) show that the R-product tables are normalised exactly when $\operatorname{Tr}[\sigma P_{AB}]=1$; without it they are not conditional distributions
-- source:
--   arXiv:2610.06767v1, Theorem 12, p. 22

import Mathlib
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_df.hex_33.Def_RealTsirelson_CorrelationSets

open scoped Kronecker Matrix ComplexOrder

namespace RealTsirelson

/-- **Theorem 12** (arXiv:2610.06767v1, p. 22). For all finite sets of settings `X, Y` and
outcomes `A, B`, with Hilbert-space dimension finite but unbounded, the five notions of separated
measurements give the same behaviours:
`C^fin_R-tensor,ℝ = C^fin_tensor,ℝ = C^fin_commuting,ℝ = C^fin_tensor = C^fin_commuting` (Eq. (109)). -/
theorem theorem_12 (X Y A B : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] :
    CRTensorR X Y A B = CTensorR X Y A B ∧ CTensorR X Y A B = CCommR X Y A B ∧
      CCommR X Y A B = CTensorC X Y A B ∧ CTensorC X Y A B = CCommC X Y A B := by sorry

end RealTsirelson
