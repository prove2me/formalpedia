-- Prove2me | Theorems.hex_c3.hex_d2.Thm_QAdviceGoodCodes_corollary_A_6
-- name    : QAdviceGoodCodes.corollary_A_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:35.193291+00:00
-- url     : https://prove2.me/theorems/c3d2a767-f14c-5e66-a03f-2e816d224bd6
-- title:
--   Corollary A.6 (Theorem 4.19) (p. 31): the dual of a multiplicity code has distance at least (k+1)/s
-- statement:
--   For every finite field $\mathbb F_q$, every integer $s\ge1$ and every positive integer $k<sq$, the dual $(\mathrm{Mult}_{s,\mathbb F_q,k})^\perp$ of the multiplicity code evaluated at all points of $\mathbb F_q$ has distance at least $(k+1)/s$: any two distinct codewords of the dual differ in at least $(k+1)/s$ coordinates.
--
--   Differences from the source:
--   - reading: Mult_{s,𝔽_q,k} := Mult_{s,𝔽_q}(1, …, q; k) → evaluation at every point of 𝔽_q, coordinates indexed by 𝔽_q; reason: for prime q the points 1, …, q are the elements of 𝔽_q (the coordinate order does not change distances); for a prime power, "1, …, q" can only mean all of 𝔽_q
--   - reading: "for all parameters s, q, and k < sq" → s ≥ 1 and 0 < k < sq; reason: Definition 4.13, which defines Mult_{s,𝔽_q,k}, requires s and k to be positive integers
-- source:
--   arXiv:2602.09385v2, Corollary A.6 (Theorem 4.19), p. 31

import Mathlib
import Definitions.hex_96.hex_1f.Def_QAdviceGoodCodes_Codes

set_option autoImplicit false

namespace QAdviceGoodCodes

/-- **Corollary A.6 (Theorem 4.19)** (arXiv:2602.09385v2, p. 31). For every finite field `F_q`,
every `s ≥ 1` and every positive integer `k < sq`, the dual `(Mult_{s,F_q,k})^⊥` of the
multiplicity code evaluated at all points of `F_q` has distance at least `(k+1)/s`. -/
theorem corollary_A_6 (F : Type) [Field F] [Fintype F] [DecidableEq F] (s : ℕ) (hs : 1 ≤ s)
    (k : ℕ) (hk0 : 0 < k) (hk : k < s * Fintype.card F) :
    HasDistance (dual (multCodeAll s F k)) (((k : ℝ) + 1) / s) := by sorry

end QAdviceGoodCodes
