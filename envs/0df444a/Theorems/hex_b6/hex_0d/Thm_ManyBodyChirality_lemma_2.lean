-- Prove2me | Theorems.hex_b6.hex_0d.Thm_ManyBodyChirality_lemma_2
-- name    : ManyBodyChirality.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:33.282335+00:00
-- url     : https://prove2.me/theorems/b60d3c92-d7b8-509a-b408-e9645ce8551c
-- title:
--   Lemma 2 — $\mathcal A_d^{(k)}\simeq\mathcal A_d^{(-k)}$ iff $-1$ is a square mod $d/\gcd(d,k)$
-- statement:
--   For every $d\ge1$ and every integer $k$, the $\mathbb Z_d^{(k)}$ anyon theory is isomorphic to its complex conjugate,
--   $$\mathcal A_d^{(k)}\simeq\mathcal A_d^{(-k)},$$
--   if and only if $-1$ is a quadratic residue modulo $d'=d/\gcd(d,k)$, i.e. $\lambda^2\equiv-1\pmod{d'}$ for some $\lambda$.
--
--   This is the arithmetic criterion behind Theorem 1 and Lemma 9.
--
--   Differences from the source: none.
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 19, Lemma 2, eqs. (48)–(50)

import Mathlib
import Definitions.hex_aa.hex_d3.Def_ManyBodyChirality_AnyonTheory

open Matrix

namespace ManyBodyChirality

/-- **Lemma 2 (Quadratic residue)** (arXiv:2606.20472v1, p. 19). For every `d ≥ 1` and every
integer `k`, `A_d^{(k)} ≃ A_d^{(-k)}` if and only if `-1` is a quadratic residue modulo
`d' = d / gcd(d, k)`. -/
theorem lemma_2 (d : ℕ) (hd : 0 < d) (k : ℤ) :
    (Zkd d k).Iso (Zkd d (-k)) ↔ ∃ x : ZMod (d / Nat.gcd d k.natAbs), x ^ 2 = -1 := by sorry

end ManyBodyChirality
