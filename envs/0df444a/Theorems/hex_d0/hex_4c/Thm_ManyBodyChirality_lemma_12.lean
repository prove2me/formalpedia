-- Prove2me | Theorems.hex_d0.hex_4c.Thm_ManyBodyChirality_lemma_12
-- name    : ManyBodyChirality.lemma_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:16.94216+00:00
-- url     : https://prove2.me/theorems/d04c689c-0c2f-516a-bd09-d009396ece2e
-- title:
--   Lemma 12 — factorization of edge charges $\langle W_{AB}\rangle\langle W_{AD}\rangle=1$
-- statement:
--   Let $d$ be odd, $k$ coprime to $d$, and consider the Fig. 6 partition at scale $n\ge1$ with $\rho=\rho_{ABCD}$. Let $\tilde N_A,\tilde N_B,\tilde N_C,\tilde N_D$ be string-like operators for $\rho$ connecting $AB$–$AD$, $AB$–$BC$, $BC$–$CD$ and $CD$–$AD$ respectively (Fig. 10), such that $\tilde N=\tilde N_A\tilde N_B\tilde N_C\tilde N_D$ is a strong symmetry of $\rho$. Then
--   $$\langle W_{AB}\rangle\,\langle W_{AD}\rangle=1\qquad\text{in }(\tilde N_A\otimes I)|\Psi_\rho\rangle .$$
--
--   Differences from the source:
--   - reading: the partition of Fig. 6 ($ABCD$ an open disk, $D$ central, all pairs adjacent, $E$ the surrounding region) → the pinwheel partition at scale $n$: hexagon $|x_1|,|x_2|,|x_1+x_2|<3n+1$; $D$ the triangle $x_1>-n,x_2>-n,x_1+x_2<n$; $A,B,C$ cut off by the rays continuing its sides; reason: the figure is schematic; every interface runs through face centres along lattice lines, as in eqs. (134)–(136), and each pair of parts shares an edge
--   - encoding: the Fig. 6 geometry → scale $n\ge1$; reason: at $n=0$ the triangle $D$ is empty and the tri-junction faces do not exist
--   - reading: $\tilde N_A$ 'a part of a strong symmetry operator $\tilde N$' → $\tilde N=\tilde N_A\tilde N_B\tilde N_C\tilde N_D$ a strong symmetry with each factor string-like on its own part as in Fig. 10; reason: the transport loop of eq. (150) used in the proof
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 43, Lemma 12, eqs. (149)–(150), Fig. 10

import Mathlib
import Definitions.hex_34.hex_22.Def_ManyBodyChirality_EdgeCharges

open Matrix

namespace ManyBodyChirality

/-- **Lemma 12** (arXiv:2606.20472v1, p. 43, eq. (149)). Fig. 6 partition at scale `n`, odd `d`.
Let `Ñ_A, Ñ_B, Ñ_C, Ñ_D` be string-like operators for `ρ_ABCD` (connecting `AB`–`AD`, `AB`–`BC`,
`BC`–`CD`, `CD`–`AD`, as in Fig. 10) whose product `Ñ = Ñ_A Ñ_B Ñ_C Ñ_D` is a strong symmetry of
`ρ_ABCD`. Then `⟨W_AB⟩⟨W_AD⟩ = 1` in `(Ñ_A ⊗ I)|Ψ_ρ⟩`. -/
theorem lemma_12 (d : ℕ) [NeZero d] (hd : Odd d) (k : ℤ) (hk : Int.gcd k d = 1) (n : ℕ)
    (hn : 1 ≤ n)
    (NA NB NC ND : Matrix (Site (fig6Region n) → ZMod d) (Site (fig6Region n) → ZMod d) ℂ)
    (hA : IsStringLike d k n NA 0 1 3) (hB : IsStringLike d k n NB 1 0 2)
    (hC : IsStringLike d k n NC 2 1 3) (hD : IsStringLike d k n ND 3 2 0)
    (hstrong : IsStrongSym (NA * NB * NC * ND) (fig6State d k n)) :
    expect (edgeCharge d k n 0 1) (excited d k n NA) *
      expect (edgeCharge d k n 0 3) (excited d k n NA) = 1 := by sorry

end ManyBodyChirality
