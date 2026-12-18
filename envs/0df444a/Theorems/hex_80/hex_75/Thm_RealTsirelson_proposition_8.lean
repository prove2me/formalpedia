-- Prove2me | Theorems.hex_80.hex_75.Thm_RealTsirelson_proposition_8
-- name    : RealTsirelson.proposition_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:55.532849+00:00
-- url     : https://prove2.me/theorems/8075bbe2-786d-5b48-b008-e68898299e5f
-- title:
--   Proposition 8 — real finite-dimensional Tsirelson equivalence $C^{\rm fin}_{R\text{-tensor},\mathbb R}=C^{\rm fin}_{{\rm tensor},\mathbb R}=C^{\rm fin}_{{\rm commuting},\mathbb R}$
-- statement:
--   **Proposition 8 (real finite-dimensional Tsirelson equivalence).** For all finite sets of settings $X,Y$ and outcomes $A,B$, the behaviours achievable with real R-product, real tensor-product and real commuting measurements, over all finite dimensions, are the same:
--   $$C^{\rm fin}_{R\text{-tensor},\mathbb R}=C^{\rm fin}_{{\rm tensor},\mathbb R}=C^{\rm fin}_{{\rm commuting},\mathbb R}\quad\text{(Eqs. (86), (102))}.$$
--
--   Differences from the source:
--   - reading: "commuting, tensor-product, or R-product real measurements are equivalent", with display (86) $C^{\rm fin}_{{\rm tensor},\mathbb R}=C^{\rm fin}_{{\rm commuting},\mathbb R}$ → both equalities $C^{\rm fin}_{R\text{-tensor},\mathbb R}=C^{\rm fin}_{{\rm tensor},\mathbb R}$ and $C^{\rm fin}_{{\rm tensor},\mathbb R}=C^{\rm fin}_{{\rm commuting},\mathbb R}$; reason: the proposition's words name all three models, and Eq. (102) and Remark 11 record the R-product equality
--   - encoding: arbitrary finite-dimensional Hilbert spaces, dimension finite but unbounded → spaces $\mathbb C^d$, $\mathbb R^d$ indexed by `Fin d` for every $d\in\mathbb N$ (an existential over all dimensions); reason: every finite-dimensional Hilbert space is isometric to $\mathbb K^d$
--   - reading: real dimensions assumed even ($2d$) "for representational simplicity" (p. 15) → the real tensor-product and commuting sets range over all finite dimensions; reason: p. 15 states that this is a convention; padding a real model with an orthogonal direction on which every effect acts as $1$ or $0$ and the state vanishes keeps its behaviour, so the sets are the same
--   - reading: R-product behaviours $\operatorname{Tr}[\sigma(\tilde A\otimes_R\tilde B)]$ for "all possible dimensions, states, and pairs of POVMs" (p. 16) → real state $\sigma$ with $\operatorname{Tr}[\sigma P_{AB}]=1$ (Eq. (76)), no conditions (77); reason: Eqs. (75)–(76) show that the R-product tables are normalised exactly when $\operatorname{Tr}[\sigma P_{AB}]=1$; without it they are not conditional distributions
-- source:
--   arXiv:2610.06767v1, Proposition 8, p. 18

import Mathlib
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_df.hex_33.Def_RealTsirelson_CorrelationSets

open scoped Kronecker Matrix ComplexOrder

namespace RealTsirelson

/-- **Proposition 8** (real finite-dimensional Tsirelson equivalence, arXiv:2610.06767v1, p. 18).
For all finite sets of settings `X, Y` and outcomes `A, B`, the behaviours of real R-product,
real tensor-product and real commuting measurements over all finite dimensions coincide:
`C^fin_R-tensor,ℝ = C^fin_tensor,ℝ = C^fin_commuting,ℝ` (Eqs. (86), (102)). -/
theorem proposition_8 (X Y A B : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] :
    CRTensorR X Y A B = CTensorR X Y A B ∧ CTensorR X Y A B = CCommR X Y A B := by sorry

end RealTsirelson
