-- Prove2me | Theorems.hex_c0.hex_10.Thm_CatalyticQEC_ea_hamming_bound
-- name    : CatalyticQEC.ea_hamming_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:41.441482+00:00
-- url     : https://prove2.me/theorems/c010ead4-a475-5347-85d9-9b00d0a4a4fe
-- title:
--   EA quantum Hamming bound (Sec. 6, p. 24) — Σ_{j≤⌊(d−1)/2⌋} 3^j C(n,j) ≤ 2^{n−k+c} for non-degenerate codes
-- statement:
--   For every non-degenerate $[[n,k,d;c]]$ code, i.e. every $C\le(\mathbb Z_2)^{2n}$ with $\dim C=n+k-c$, $c=\tfrac12\dim\mathrm{symp}(C^\perp)$ and every nonzero $u\in C$ of weight $\ge d$: $\sum_{j=0}^{\lfloor(d-1)/2\rfloor}3^j\binom nj\le2^{n-k+c}$.
--
--   Differences from the source:
--   - generalization: a non-degenerate [[n, k, d; c]] code (distance d, condition ii never invoked) → IsNondegDist C d: every nonzero u ∈ C has wt(u) ≥ d; reason: covers every non-degenerate code of distance d (and also allows larger minimum weight)
--   - encoding: 2^{n−k+c} → 2 ^ (n + c − k) in ℕ; reason: n + c − k = dim C^⊥ ≥ 0, so the subtraction is exact
-- source:
--   arXiv:quant-ph/0608027v2, EA quantum Hamming bound (Sec. 6, p. 24), p. 24

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Sec. 6, EA quantum Hamming bound (p. 24).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **EA quantum Hamming bound** (Sec. 6, p. 24). Every non-degenerate `[[n, k, d; c]]` code satisfies
`Σ_{j=0}^{⌊(d-1)/2⌋} 3^j (n choose j) ≤ 2^{n-k+c}`. (`n + c - k = dim C^⊥ ≥ 0`, so the natural-number
subtraction is exact.) -/
theorem ea_hamming_bound {n k c d : ℕ} (C : Submodule (ZMod 2) (SympVec (Fin n)))
    (hC : IsCodeParams n k c C) (hd : IsNondegDist C d) :
    ∑ j ∈ Finset.range ((d - 1) / 2 + 1), 3 ^ j * n.choose j ≤ 2 ^ (n + c - k) := by sorry

end CatalyticQEC
