-- Prove2me | Theorems.hex_96.hex_df.Thm_ManyBodyChirality_lemma_13
-- name    : ManyBodyChirality.lemma_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:17.108524+00:00
-- url     : https://prove2.me/theorems/96df7de1-926c-5362-a846-6133212538b4
-- title:
--   Lemma 13 — $\mathcal S_{\mathrm{code}}$ has $N-1$ logical qudits
-- statement:
--   Let $d$ be odd, $k$ coprime to $d$, and consider the Fig. 6 partition at scale $n\ge1$. Let $m_{AB},m_{AC},\dots$ be the numbers of faces cut by the $AB,AC,\dots$ edges and
--   $$N=(m_{AB}+1)+(m_{AC}+1)+(m_{AD}+1)+(m_{BC}+1)+(m_{BD}+1)+(m_{CD}+1).$$
--   Then the code $\mathcal S_{\mathrm{code}}$ of eq. (152) supports $N-1$ logical qudits: its code space has dimension $d^{N-1}$.
--
--   Differences from the source:
--   - reading: the partition of Fig. 6 ($ABCD$ an open disk, $D$ central, all pairs adjacent, $E$ the surrounding region) → the pinwheel partition at scale $n$: hexagon $|x_1|,|x_2|,|x_1+x_2|<3n+1$; $D$ the triangle $x_1>-n,x_2>-n,x_1+x_2<n$; $A,B,C$ cut off by the rays continuing its sides; reason: the figure is schematic; every interface runs through face centres along lattice lines, as in eqs. (134)–(136), and each pair of parts shares an edge
--   - encoding: the Fig. 6 geometry → scale $n\ge1$; reason: at $n=0$ the triangle $D$ is empty and the tri-junction faces do not exist
--   - encoding: 'the code supports $k=N-1$ logical qudits' → the joint $+1$ eigenspace of the generators has dimension $d^{N-1}$; reason: standard meaning of the number of logical qudits
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, pp. 44–45, Lemma 13, eqs. (153)–(154)

import Mathlib
import Definitions.hex_34.hex_22.Def_ManyBodyChirality_EdgeCharges

open Matrix

namespace ManyBodyChirality

/-- **Lemma 13** (arXiv:2606.20472v1, pp. 44–45, eqs. (153)–(154)). Fig. 6 partition at scale `n`,
odd `d`. With `m_E` the number of faces cut by the edge `E ∈ {AB, AC, AD, BC, BD, CD}` and
`N = ∑_E (m_E + 1)`, the code `S_code` of eq. (152) supports `N - 1` logical qudits: its code space
has dimension `d^{N-1}`. -/
theorem lemma_13 (d : ℕ) [NeZero d] (hd : Odd d) (k : ℤ) (hk : Int.gcd k d = 1) (n : ℕ)
    (hn : 1 ≤ n) :
    Module.finrank ℂ (codeSpace d k n) =
      d ^ ((mEdge n 0 1 + 1) + (mEdge n 0 2 + 1) + (mEdge n 0 3 + 1) +
        (mEdge n 1 2 + 1) + (mEdge n 1 3 + 1) + (mEdge n 2 3 + 1) - 1) := by sorry

end ManyBodyChirality
