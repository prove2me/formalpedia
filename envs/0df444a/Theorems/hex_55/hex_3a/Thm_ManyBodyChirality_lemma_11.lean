-- Prove2me | Theorems.hex_55.hex_3a.Thm_ManyBodyChirality_lemma_11
-- name    : ManyBodyChirality.lemma_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:21.598656+00:00
-- url     : https://prove2.me/theorems/553a426d-90ad-5ac3-8ff1-b5b1a9c5a26c
-- title:
--   Lemma 11 — conservation of the total edge charge $\langle W_{AD}W_{AB}\rangle=1$
-- statement:
--   Let $d$ be odd, $k$ coprime to $d$, and consider the Fig. 6 partition at scale $n\ge1$ with $\rho=\rho_{ABCD}$. For a string-like operator $\tilde N_A$ for $\rho$ connecting the $AB$ and $AD$ edges, the decorated edge charges satisfy
--   $$\langle W_{AD}W_{AB}\rangle=1\qquad\text{in }(\tilde N_A\otimes I)|\Psi_\rho\rangle .$$
--
--   Differences from the source:
--   - reading: the partition of Fig. 6 ($ABCD$ an open disk, $D$ central, all pairs adjacent, $E$ the surrounding region) → the pinwheel partition at scale $n$: hexagon $|x_1|,|x_2|,|x_1+x_2|<3n+1$; $D$ the triangle $x_1>-n,x_2>-n,x_1+x_2<n$; $A,B,C$ cut off by the rays continuing its sides; reason: the figure is schematic; every interface runs through face centres along lattice lines, as in eqs. (134)–(136), and each pair of parts shares an edge
--   - encoding: the Fig. 6 geometry → scale $n\ge1$; reason: at $n=0$ the triangle $D$ is empty and the tri-junction faces do not exist
--   - reading: $\langle W_{AD}W_{AB}\otimes I\rangle$ → $\langle W_{AD}W_{AB}\rangle$ with $W_{XY}$ the doubled decorated edge charge of eq. (136); reason: $W_{XY}$ already acts on both layers (p. 39)
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 41, Lemma 11, eq. (144)

import Mathlib
import Definitions.hex_34.hex_22.Def_ManyBodyChirality_EdgeCharges

open Matrix

namespace ManyBodyChirality

/-- **Lemma 11** (arXiv:2606.20472v1, p. 41, eq. (144)). Fig. 6 partition at scale `n`, odd `d`.
For a string-like operator `Ñ_A` for `ρ_ABCD` connecting the `AB` and `AD` edges,
`⟨W_AD W_AB⟩ = 1` in `(Ñ_A ⊗ I)|Ψ_ρ⟩` (conservation of the total edge charge). -/
theorem lemma_11 (d : ℕ) [NeZero d] (hd : Odd d) (k : ℤ) (hk : Int.gcd k d = 1) (n : ℕ)
    (hn : 1 ≤ n)
    (N : Matrix (Site (fig6Region n) → ZMod d) (Site (fig6Region n) → ZMod d) ℂ)
    (hN : IsStringLike d k n N 0 1 3) :
    expect (edgeCharge d k n 0 3 * edgeCharge d k n 0 1) (excited d k n N) = 1 := by sorry

end ManyBodyChirality
