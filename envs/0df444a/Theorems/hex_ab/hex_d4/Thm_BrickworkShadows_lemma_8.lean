-- Prove2me | Theorems.hex_ab.hex_d4.Thm_BrickworkShadows_lemma_8
-- name    : BrickworkShadows.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:40:02.965083+00:00
-- url     : https://prove2.me/theorems/abd427b1-3004-5637-8003-717609fe76fc
-- title:
--   Lemma 8 — $\mathrm{Tr}_3P_{\mathrm{sym}3}=\frac{d+2}6(\mathbb 1+F)$
-- statement:
--   On three copies of $\mathbb C^d$ ($d\ge1$), the partial trace over the third copy of the projector onto the symmetric subspace is $\mathrm{Tr}_3P_{\mathrm{sym}3}=\frac{d+2}{6}(\mathbb 1+F)$, with $F$ the flip of the two remaining copies.
--
--   Differences from the source:
--   - reading: "Given two copies of a system of 3 qubits", with d free in Eq. (66) → three copies of ℂ^d, for every d ≥ 1; reason: the statement's P_sym3, Tr₃ and the free d, and the proof's S₃ decomposition, fix three copies of a d-dimensional system; Proposition 9 applies it with d = 4 (two-qubit sites)
-- source:
--   arXiv:2211.09835v2, Lemma 8, p. 22

import Mathlib
import Definitions.hex_c8.hex_3f.Def_BrickworkShadows_SymProjector

namespace BrickworkShadows

/-- arXiv:2211.09835v2, Lemma 8, p. 22: on three copies of `ℂ^d` (`d ≥ 1`), the partial trace over the
third copy of the projector onto the symmetric subspace is `Tr₃ P_sym3 = ((d + 2)/6)(1 + F)`, with
`F` the flip of the remaining two copies. -/
theorem lemma_8 (d : ℕ) (hd : 1 ≤ d) :
    ptrace3 d (symProj3 d) = (((d : ℂ) + 2) / 6) • (1 + swapOp (Fin d)) := by sorry

end BrickworkShadows
