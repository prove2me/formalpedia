-- Prove2me | Theorems.hex_a2.hex_a1.Thm_FullHolant_Supplement_lemma_F_6_8_even_dihedral
-- name    : FullHolant.Supplement.lemma_F_6_8_even_dihedral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:26:16.2609+00:00
-- url     : https://prove2.me/theorems/a2a15bfe-b67e-5610-a3cb-5f348e5af212
-- title:
--   Theorem F.6.8 (even dihedral case) — the involutions $r^{m/2}$ and $z\,r^{m/2}$ commute with the reflection $z$
-- statement:
--   Let $m = 2k$ with $k \ge 1$, and let $D_{2m} = \langle r, z \mid r^m = z^2 = 1,\ zrz = r^{-1}\rangle$ be the dihedral group of order $2m$. Let $z = sr^j$ be any reflection.
--
--   1. The half-turn $r^{k} = r^{m/2}$ and the reflection $z\,r^{k}$ both commute with $z$.
--   2. Both differ from $z$, and both are involutions: $(r^k)^2 = (z r^k)^2 = 1$.
--   3. If $G \le D_{2m}$ has index two and $z \notin G$, then exactly one of $r^k$ and $z r^k$ belongs to $G$.
--
--   In the proof of Theorem F.6.8 with $H \cong D_{2m}$, $m$ even and $[Z]$ a reflection, this produces an involution in the transfer group $G$ that commutes with $[Z]$ and differs from it, whether $G = H$ or $[H:G] = 2$. Such an involution is anti-diagonal and gives a weighted equality.
--
--   **Formalization Note.** $D_{2m}$ is Mathlib's `DihedralGroup (2 * k)`, with rotations `r i` and reflections `sr i`, $i \in \mathbb Z/2k$. The reflection $z$ is `sr j`. "Exactly one" is `Xor`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.8 ('Suppose instead that [Z] is a reflection and m is even. The two involutions r^{m/2}, [Z]r^{m/2} commute with [Z] and differ from it. If G = H, both belong to G. If [H : G] = 2, then [Z] ∉ G, and the two displayed elements lie in opposite cosets of G. Hence exactly one belongs to G'), p.F-31 (PDF p.49).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_8_even_dihedral
    (k : ℕ) (hk : 1 ≤ k) (j : ZMod (2 * k)) :
    (DihedralGroup.r (k : ZMod (2 * k)) * DihedralGroup.sr j = DihedralGroup.sr j * DihedralGroup.r (k : ZMod (2 * k))) ∧
    ((DihedralGroup.sr j * DihedralGroup.r (k : ZMod (2 * k))) * DihedralGroup.sr j =
      DihedralGroup.sr j * (DihedralGroup.sr j * DihedralGroup.r (k : ZMod (2 * k)))) ∧
    DihedralGroup.r (k : ZMod (2 * k)) ≠ DihedralGroup.sr j ∧
    DihedralGroup.sr j * DihedralGroup.r (k : ZMod (2 * k)) ≠ DihedralGroup.sr j ∧
    DihedralGroup.r (k : ZMod (2 * k)) ^ 2 = 1 ∧
    (DihedralGroup.sr j * DihedralGroup.r (k : ZMod (2 * k))) ^ 2 = 1 ∧
    (∀ G : Subgroup (DihedralGroup (2 * k)), G.index = 2 → DihedralGroup.sr j ∉ G →
      Xor (DihedralGroup.r (k : ZMod (2 * k)) ∈ G)
        (DihedralGroup.sr j * DihedralGroup.r (k : ZMod (2 * k)) ∈ G)) := by sorry

end FullHolant.Supplement
