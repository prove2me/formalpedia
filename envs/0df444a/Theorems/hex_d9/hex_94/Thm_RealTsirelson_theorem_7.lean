-- Prove2me | Theorems.hex_d9.hex_94.Thm_RealTsirelson_theorem_7
-- name    : RealTsirelson.theorem_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:51.911016+00:00
-- url     : https://prove2.me/theorems/d994c76e-aa71-5490-b49a-acf34b698def
-- title:
--   Theorem 7 — complex finite-dimensional Tsirelson equivalence $C^{\rm fin}_{\rm tensor}=C^{\rm fin}_{\rm commuting}$
-- statement:
--   **Theorem 7.** For all finite sets of settings $X,Y$ and outcomes $A,B$, the sets of behaviours achievable with complex tensor-product measurements and with complex commuting measurements, over all finite dimensions, are equal:
--   $$C^{\rm fin}_{\rm tensor}=C^{\rm fin}_{\rm commuting}.\quad(48)$$
--
--   Differences from the source:
--   - encoding: probabilities $\operatorname{Tr}[\rho\,\cdot\,]$ of complex models → $\operatorname{Re}\operatorname{Tr}[\rho\,\cdot\,]$; reason: the trace of a state times an effect (or a product of commuting effects) is real; no value changes
--   - encoding: arbitrary finite-dimensional Hilbert spaces, dimension finite but unbounded → spaces $\mathbb C^d$, $\mathbb R^d$ indexed by `Fin d` for every $d\in\mathbb N$ (an existential over all dimensions); reason: every finite-dimensional Hilbert space is isometric to $\mathbb K^d$
-- source:
--   arXiv:2610.06767v1, Theorem 7, p. 12

import Mathlib
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_df.hex_33.Def_RealTsirelson_CorrelationSets

open scoped Kronecker Matrix ComplexOrder

namespace RealTsirelson

/-- **Theorem 7** (arXiv:2610.06767v1, p. 12). For all finite sets of settings `X, Y` and outcomes
`A, B`, the complex tensor-product and commuting-operator behaviours over all finite dimensions
coincide: `C^fin_tensor = C^fin_commuting` (Eq. (48)). -/
theorem theorem_7 (X Y A B : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] :
    CTensorC X Y A B = CCommC X Y A B := by sorry

end RealTsirelson
