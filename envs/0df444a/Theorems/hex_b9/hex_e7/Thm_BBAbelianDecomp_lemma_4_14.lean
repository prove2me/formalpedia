-- Prove2me | Theorems.hex_b9.hex_e7.Thm_BBAbelianDecomp_lemma_4_14
-- name    : BBAbelianDecomp.lemma_4_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:04.396056+00:00
-- url     : https://prove2.me/theorems/b9e708d9-0881-51ab-9957-0aae045064a7
-- title:
--   Lemma 4.14 — main term $V(h)(1+\varepsilon(h))+E(h)$ with $|\varepsilon(h)|\le(1+e^{30d}/(2h+1))^d-1$
-- statement:
--   Let $G$ be a finite Abelian group, $K\le G$, $d\ge1$, let $M,h\ge1$ be integers, and let $g_1,\dots,g_d\in G$. With $L_M$, $V(h)$, $E(h)$ and $\varepsilon(h)$ as in Equations (16)-(18),
--   $$|L_M\cap[-h,h]^d|=V(h)\big(1+\varepsilon(h)\big)+E(h),\qquad |\varepsilon(h)|\le\Big(1+\frac{e^{30d}}{2h+1}\Big)^d-1.$$
--   If moreover $d\ge2$ and $h\ge e^{31d}$, then $|\varepsilon(h)|\le0.145\,e^{31d}/h$.
--
--   The lemma evaluates the trivial-character contribution exactly and bounds the low-order characters deterministically. The only remaining term is the high-order term $E(h)$.
--
--   Differences from the source: none.
-- source:
--   Luo, Li, Le Gall, Improved Quantum Algorithms for Black-Box Abelian Group Decomposition, arXiv:2609.36480v2, Lemma 4.14, p. 25 (PDF 25)

import Mathlib
import Definitions.hex_b7.hex_96.Def_BBAbelianDecomp_Character

namespace BBAbelianDecomp

open Classical in
/-- arXiv:2609.36480v2, Lemma 4.14, p. 25 (PDF 25), Equations (19)–(20). For `K ≤ G`, `d ≥ 1`,
integers `M, h ≥ 1` and `g_1, …, g_d ∈ G`:
`|L_M ∩ [−h, h]^d| = V(h)(1 + ε(h)) + E(h)` with `|ε(h)| ≤ (1 + e^{30d}/(2h+1))^d − 1`; if moreover
`d ≥ 2` and `h ≥ e^{31d}`, then `|ε(h)| ≤ 0.145 e^{31d}/h`. -/
theorem lemma_4_14 (G : Type*) [AddCommGroup G] [Fintype G] (K : AddSubgroup G) (d M h : ℕ)
    (hd : 1 ≤ d) (hM : 1 ≤ M) (hh : 1 ≤ h) (g : Fin d → G) :
    ((((box (Fin d) h).filter fun z => z ∈ LMd M K g).card : ℕ) : ℂ) =
        (Vh M K g h : ℂ) * (1 + epsh M K g h) + Eh M K g h ∧
      ‖epsh M K g h‖ ≤ (1 + Real.exp (30 * d) / (2 * h + 1)) ^ d - 1 ∧
      (2 ≤ d → Real.exp (31 * d) ≤ h → ‖epsh M K g h‖ ≤ 0.145 * Real.exp (31 * d) / h) := by sorry

end BBAbelianDecomp
