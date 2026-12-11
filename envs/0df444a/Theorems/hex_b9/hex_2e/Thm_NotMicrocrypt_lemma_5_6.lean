-- Prove2me | Theorems.hex_b9.hex_2e.Thm_NotMicrocrypt_lemma_5_6
-- name    : NotMicrocrypt.lemma_5_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:41.927011+00:00
-- url     : https://prove2.me/theorems/b92e221e-88d2-58dd-9b0a-d3817a1e2631
-- title:
--   Lemma 5.6 — $H(r,q)\le4(t+g)$
-- statement:
--   In the setting of Theorem 5.5, let $|\psi\rangle,|\phi\rangle$ be normalized on a finite set $X$ with basis distributions $p,r$. Let $q$ be any distribution, $g=H(p,q)$ and $t=H(R_{\psi,q},R_{\phi,q})$. Then $H(r,q)\le4(t+g)$.
--
--   Differences from the source:
--   - reading: "H(r, q) ≤ 4(t + g)" with p, q, r, g, t from the surrounding text → the binders of Theorem 5.5 (ψ, ϕ normalized, q a distribution, r = p_ϕ, g = H(p_ψ, q), t = H(R_{ψ,q}, R_{ϕ,q})); reason: the lemma is printed without hypotheses directly after Theorem 5.5 (p. 20-21)
--   - generalization: states on X = {0,1}^n → states on any finite set X; reason: specializes at X = {0,1}^n; the argument uses only finiteness
-- source:
--   Gulati, Khurana, Tomer, How Not to Build Microcrypt, arXiv:2609.30253v1, Lemma 5.6, p. 21

import Mathlib
import Definitions.hex_21.hex_86.Def_NotMicrocrypt_SwapMeas

open scoped BigOperators Matrix ComplexOrder

namespace NotMicrocrypt

/-- **Lemma 5.6**, arXiv:2609.30253v1, p. 21, in the setting of Theorem 5.5: for normalized `ψ, ϕ` on a
finite set `X` with basis distributions `p, r`, any distribution `q`, `g := H(p, q)` and
`t := H(R_{ψ,q}, R_{ϕ,q})`: `H(r, q) ≤ 4(t + g)`. -/
theorem lemma_5_6 {X : Type} [Fintype X] [DecidableEq X] (ψ ϕ : X → ℂ)
    (hψ : IsUnitVec ψ) (hϕ : IsUnitVec ϕ) (q : X → ℝ) (hq : IsDist q) :
    hell (basisDist ϕ) q ≤ 4 * (hell (R ψ q) (R ϕ q) + hell (basisDist ψ) q) := by sorry

end NotMicrocrypt
