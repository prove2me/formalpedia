-- Prove2me | Theorems.hex_8d.hex_42.Thm_RealTsirelson_eq_81_85
-- name    : RealTsirelson.eq_81_85
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:55.130937+00:00
-- url     : https://prove2.me/theorems/8d425c45-b717-518e-a861-1f0794d561af
-- title:
--   Equations (81) and (85) — $C^{\rm fin}_{\rm tensor}=C^{\rm fin}_{R\text{-tensor},\mathbb R}$ and $C^{\rm fin}_{\rm tensor}=C^{\rm fin}_{{\rm tensor},\mathbb R}$
-- statement:
--   **Equations (81) and (85) (Section 3.3.1).** For all finite sets of settings $X,Y$ and outcomes $A,B$, over all finite dimensions, the complex tensor-product behaviours coincide with the real R-product behaviours and with the real tensor-product behaviours:
--   $$C^{\rm fin}_{\rm tensor}=C^{\rm fin}_{R\text{-tensor},\mathbb R}\quad(81),\qquad C^{\rm fin}_{\rm tensor}=C^{\rm fin}_{{\rm tensor},\mathbb R}\quad(85).$$
--
--   Differences from the source:
--   - encoding: probabilities $\operatorname{Tr}[\rho\,\cdot\,]$ of complex models → $\operatorname{Re}\operatorname{Tr}[\rho\,\cdot\,]$; reason: the trace of a state times an effect (or a product of commuting effects) is real; no value changes
--   - encoding: arbitrary finite-dimensional Hilbert spaces, dimension finite but unbounded → spaces $\mathbb C^d$, $\mathbb R^d$ indexed by `Fin d` for every $d\in\mathbb N$ (an existential over all dimensions); reason: every finite-dimensional Hilbert space is isometric to $\mathbb K^d$
--   - reading: real dimensions assumed even ($2d$) "for representational simplicity" (p. 15) → the real tensor-product and commuting sets range over all finite dimensions; reason: p. 15 states that this is a convention; padding a real model with an orthogonal direction on which every effect acts as $1$ or $0$ and the state vanishes keeps its behaviour, so the sets are the same
--   - reading: R-product behaviours $\operatorname{Tr}[\sigma(\tilde A\otimes_R\tilde B)]$ for "all possible dimensions, states, and pairs of POVMs" (p. 16) → real state $\sigma$ with $\operatorname{Tr}[\sigma P_{AB}]=1$ (Eq. (76)), no conditions (77); reason: Eqs. (75)–(76) show that the R-product tables are normalised exactly when $\operatorname{Tr}[\sigma P_{AB}]=1$; without it they are not conditional distributions
-- source:
--   arXiv:2610.06767v1, Equations (81) and (85) (Section 3.3.1), p. 17

import Mathlib
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_df.hex_33.Def_RealTsirelson_CorrelationSets

open scoped Kronecker Matrix ComplexOrder

namespace RealTsirelson

/-- **Equations (81) and (85)** (Section 3.3.1, arXiv:2610.06767v1, p. 17). For all finite sets of
settings `X, Y` and outcomes `A, B`, over all finite dimensions,
`C^fin_tensor = C^fin_R-tensor,ℝ` (81) and `C^fin_tensor = C^fin_tensor,ℝ` (85). -/
theorem eq_81_85 (X Y A B : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] :
    CTensorC X Y A B = CRTensorR X Y A B ∧ CTensorC X Y A B = CTensorR X Y A B := by sorry

end RealTsirelson
