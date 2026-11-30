-- Prove2me | Theorems.hex_5d.hex_06.Thm_FullHolant_Supplement_lemma_F_6_7_groups
-- name    : FullHolant.Supplement.lemma_F_6_7_groups
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:38:54.230647+00:00
-- url     : https://prove2.me/theorems/5d063792-faec-555c-8753-f1274a3ff5ce
-- title:
--   Lemma F.6.7 (items 1 and 4) — dihedral and $A_5$ group facts
-- statement:
--   Let $m \ge 1$ and let
--
--   $$D_{2m} = \langle r, s \mid r^m = s^2 = 1,\ srs = r^{-1} \rangle$$
--
--   be the dihedral group of order $2m$, with rotations $r^i$ and reflections $sr^i$.
--
--   1. The rotations $\langle r \rangle \cong C_m$ form a normal subgroup of index two, and every element outside it is a reflection and an involution.
--   2. If $m$ is odd, the rotation group is the **unique** index-two subgroup of $D_{2m}$.
--   3. If $m$ is even, the only nonidentity rotational involution is the central element $r^{m/2}$.
--   4. The alternating group $A_5$ is simple and has no subgroup of index two.
--
--   The finite projective-group analysis of the height-one mountain case (Theorem F.6.8 and its sequels) uses these facts to identify the transfer group and its index-two subgroups.
--
--   **Formalization Note.** $D_{2m}$ is Mathlib's `DihedralGroup m`, with rotations `r i` and reflections `sr i` for `i : ZMod m`, and the rotation group is `Subgroup.zpowers (r 1)`. Item 3 is stated as: if $r^i r^i = 1$ and $r^i \neq 1$, then $i = m/2$ in $\mathbb{Z}/m$. $A_5$ is `alternatingGroup (Fin 5)`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.6.7, items 1 and 4, p.F-29 (PDF p.47).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

open DihedralGroup

/-- **Lemma F.6.7, items 1 and 4.** Dihedral group facts (rotation subgroup of index two, reflections
are involutions, uniqueness of the index-two subgroup for odd `m`, the unique nonidentity rotational
involution for even `m`) and: `A₅` is simple with no index-two subgroup. -/
theorem lemma_F_6_7_groups (m : ℕ) (hm : 1 ≤ m) :
    (∀ i : ZMod m, sr i * sr i = 1 ∧ sr i ∉ Subgroup.zpowers (r 1 : DihedralGroup m)) ∧
    (Subgroup.zpowers (r 1 : DihedralGroup m)).index = 2 ∧
    (Subgroup.zpowers (r 1 : DihedralGroup m)).Normal ∧
    (Odd m → ∀ H : Subgroup (DihedralGroup m), H.index = 2 → H = Subgroup.zpowers (r 1)) ∧
    (Even m → ∀ i : ZMod m, r i * r i = 1 → r i ≠ 1 → i = ((m / 2 : ℕ) : ZMod m)) ∧
    IsSimpleGroup (alternatingGroup (Fin 5)) ∧
    ∀ H : Subgroup (alternatingGroup (Fin 5)), H.index ≠ 2 := by sorry

end FullHolant.Supplement
