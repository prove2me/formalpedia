-- Prove2me | Theorems.hex_95.hex_72.Thm_FullHolant_Supplement_eq_F_43_44_reed_muller
-- name    : FullHolant.Supplement.eq_F_43_44_reed_muller
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:59:41.474712+00:00
-- url     : https://prove2.me/theorems/9572f719-4c88-5ddb-90f9-82558f95903d
-- title:
--   Equations (F.43)–(F.44) — the Reed–Muller code $\mathrm{RM}(1,3)$ and the central restriction $R^{\mathrm{cen}}_8$
-- statement:
--   Index eight Boolean variables by the points $t \in \mathbb F_2^3$ in lexicographic order. The first-order Reed–Muller code $\mathrm{RM}(1,3)$ consists of the truth tables $(a + u\cdot t)_{t \in \mathbb F_2^3}$ of the affine functions, $a \in \mathbb F_2$, $u \in \mathbb F_2^3$. The central restriction of the Reed–Muller signature is
--   $$R^{\mathrm{cen}}_8(x) = \mathbf 1\bigl[x = (a + u\cdot t)_{t} \text{ for some } a \in \mathbb F_2,\ 0 \ne u \in \mathbb F_2^3\bigr].$$
--
--   1. $|\mathrm{RM}(1,3)| = 16$, and $R^{\mathrm{cen}}_8$ has exactly $14$ supported strings, each of Hamming weight $4$.
--   2. If two distinct pairs $\{p,q\} \ne \{p',q'\}$ have the same sum $p + q = p' + q'$, they are disjoint. Hence a matching edge can be shared by the contraction matchings $P_A, P_B$ of distinct deleted pairs only when $A \cap B = \emptyset$.
--
--   This is the arity-eight exception in the height-four mountain analysis. Its contraction for deleted variables $p,q$ is the $X$-matching product on the pairs $\{t, t+p+q\}$. By item 2, such a pair can lie in the contraction matchings of two distinct deleted pairs $A, B$ only when $A\cap B=\emptyset$, so the overlap clause of the Shao–Cai reconstruction does not apply to it.
--
--   **Formalization Note.** Points of $\mathbb F_2^3$ are `Fin 8` with the binary expansion of the index ($t = 4t_1 + 2t_2 + t_3$), addition is bitwise xor, and $u\cdot t$ is the parity of the common one-bits. All items are checked by exhaustive kernel computation.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, §F.9.3.1, Equations (F.43)–(F.44) and the paragraph after (F.44) ('This tensor has fourteen supported strings ... each contraction is an X-matching product. For deleted variables p, q, the surviving pairs are {t, t+p+q} ... A matching edge can therefore belong to both P_A and P_B, for distinct A, B, only when A ∩ B = ∅'), p.F-64 (PDF p.82).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem eq_F_43_44_reed_muller :
    (∀ p q p' q' : Fin 8, p ≠ q → p' ≠ q' → p.val ^^^ q.val = p'.val ^^^ q'.val →
      ({p, q} : Finset (Fin 8)) ≠ {p', q'} → Disjoint ({p, q} : Finset (Fin 8)) {p', q'}) ∧
    (Finset.univ.filter (fun x : Fin 8 → Bool => ∃ a : Bool, ∃ u : Fin 8,
      x = fun t : Fin 8 => a ^^ ((u.val.testBit 0 && t.val.testBit 0) ^^
        (u.val.testBit 1 && t.val.testBit 1) ^^ (u.val.testBit 2 && t.val.testBit 2)))).card = 16 ∧
    (Finset.univ.filter (fun x : Fin 8 → Bool => ∃ a : Bool, ∃ u : Fin 8, u ≠ 0 ∧
      x = fun t : Fin 8 => a ^^ ((u.val.testBit 0 && t.val.testBit 0) ^^
        (u.val.testBit 1 && t.val.testBit 1) ^^ (u.val.testBit 2 && t.val.testBit 2)))).card = 14 ∧
    (∀ a : Bool, ∀ u : Fin 8, u ≠ 0 →
      (Finset.univ.filter (fun t : Fin 8 => (a ^^ ((u.val.testBit 0 && t.val.testBit 0) ^^
        (u.val.testBit 1 && t.val.testBit 1) ^^ (u.val.testBit 2 && t.val.testBit 2))) = true)).card = 4) := by sorry

end FullHolant.Supplement
