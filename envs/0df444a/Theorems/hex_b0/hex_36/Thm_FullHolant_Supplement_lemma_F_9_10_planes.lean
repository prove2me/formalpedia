-- Prove2me | Theorems.hex_b0.hex_36.Thm_FullHolant_Supplement_lemma_F_9_10_planes
-- name    : FullHolant.Supplement.lemma_F_9_10_planes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:09:35.52613+00:00
-- url     : https://prove2.me/theorems/b036cd2a-ab67-5314-b10c-9b742e7e1a4d
-- title:
--   Lemma F.9.10 (planes) — affine planes of $\mathbb F_2^3$ and the matching criterion (F.46)
-- statement:
--   Let $V = \mathbb F_2^3$, and for $S \subseteq V$ write $\sigma(S) = \bigoplus_{s \in S} s$.
--
--   1. **Affine planes.** A four-set $S \subseteq V$ is the support of a nonconstant affine function, i.e. $S = \{t : a + u\cdot t = 1\}$ with $u \ne 0$, if and only if $\sigma(S) = 0$. Hence the central restriction of the Reed–Muller signature is
--   $$R^{\mathrm{cen}}_8(x) = \mathbf 1\Bigl[\operatorname{wt}(x) = 4,\ \bigoplus_{t : x_t = 1} t = 0\Bigr].$$
--   2. **Count.** Exactly $14$ four-sets $S \subseteq V$ satisfy $\sigma(S) = 0$: the fourteen affine planes.
--   3. **Matching criterion (F.46).** Let $|S| = 4$, $p \in S$, $q \notin S$, $h = p + q$ and $T = S \setminus \{p\}$. Then $\mathbf 1_T$ selects exactly one endpoint from each edge $\{t, t+h\}$, $t \notin \{p,q\}$, of the matching (F.41) if and only if
--   $$\sigma(S) \in \{0, h\}.$$
--
--   In Lemma F.9.10 the contraction coefficient at $\mathbf 1_T$ is $c_S + c_{S'}$ with $S' = S \triangle \{p,q\}$. Item 3 identifies which of these coefficients must equal $\lambda_{pq}$ and which must vanish. Item 1 recognizes the resulting support, the fourteen affine planes, as the central restriction of the Reed–Muller signature.
--
--   **Formalization Note.** Points of $V$ are `Fin 8` via the binary expansion of the index, $u \cdot t$ is the parity of the common one-bits, and $h = p + q$ is the bitwise xor of indices. The condition $\sigma(S) = 0$ is stated coordinatewise: for each of the three bit positions, an even number of elements of $S$ have that bit set. Likewise $\sigma(S) = h$ says that each bit count is odd exactly when the corresponding bit of $h$ is set. All items are checked by exhaustive kernel computation.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.9.10 (Eq. (F.45): supp(F_ι) = {1_S : S ∈ (F_2^3 choose 4), ⊕_{s∈S} s = 0}, 'the indicator vectors of the fourteen affine planes'), its proof (Eq. (F.46): 'The string 1_T selects one endpoint from each edge of the matching (F.41) if and only if σ(S) ∈ {0, h}'), and the equivalent form R^cen_8(x) = 1[wt(x) = 4, ⊕_{t: x_t = 1} t = 0], pp.F-64–F-65 (PDF pp.83–84).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_9_10_planes :
    (∀ S : Finset (Fin 8), S.card = 4 →
      ((∃ a : Bool, ∃ u : Fin 8, u ≠ 0 ∧ ∀ t : Fin 8,
          (t ∈ S ↔ (a ^^ ((u.val.testBit 0 && t.val.testBit 0) ^^
            (u.val.testBit 1 && t.val.testBit 1) ^^ (u.val.testBit 2 && t.val.testBit 2))) = true)) ↔
        ∀ b : Fin 3, Even (S.filter (fun t => t.val.testBit b.val)).card)) ∧
    ((Finset.univ.filter (fun S : Finset (Fin 8) =>
        S.card = 4 ∧ ∀ b : Fin 3, Even (S.filter (fun t => t.val.testBit b.val)).card)).card = 14) ∧
    (∀ S : Finset (Fin 8), S.card = 4 → ∀ p q : Fin 8, p ∈ S → q ∉ S →
      ((∀ t : Fin 8, t ≠ p → t ≠ q →
          (t ∈ S.erase p ↔ Fin.ofNat 8 (t.val ^^^ (p.val ^^^ q.val)) ∉ S.erase p)) ↔
        ((∀ b : Fin 3, Even (S.filter (fun t => t.val.testBit b.val)).card) ∨
          (∀ b : Fin 3, (¬ Even (S.filter (fun t => t.val.testBit b.val)).card ↔
            (p.val ^^^ q.val).testBit b.val))))) := by sorry

end FullHolant.Supplement
