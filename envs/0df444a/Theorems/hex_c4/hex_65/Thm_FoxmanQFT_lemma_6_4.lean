-- Prove2me | Theorems.hex_c4.hex_65.Thm_FoxmanQFT_lemma_6_4
-- name    : FoxmanQFT.lemma_6_4
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:00.8504+00:00
-- url     : https://prove2.me/theorems/c465dc5c-fb18-5b04-8354-d1254bdc1908
-- title:
--   Lemma 6.4 — the embedding map promotes Fourier states
-- statement:
--   Let $C\subseteq A$ be consecutive members of a chain of diagram algebras with a subalgebra adapted system of Fourier bases ($d\ge1$). For every $c\in C$,
--   $$\mathcal E(A,C)\cdot\widetilde{\mathrm{FT}}_C|c\rangle=\widetilde{\mathrm{FT}}_A|c\rangle,$$
--   and for $B\subseteq C\subseteq A$, $\mathcal E(A,C)\,\mathcal E(C,B)=\mathcal E(A,B)$.
--
--   Differences from the source:
--   - generalization: A, C members of the chains of Section 5.3 with the paper's basis → any subalgebra adapted system along any increasing chain of diagram algebras; reason: the proof uses only (5.7); specializes to the paper's chains
--   - encoding: c ∈ C → coordinates of c on the scaled basis of C, the same coordinates on B(C) ⊆ B(A); reason: a diagram has the same scale in C and in A
--   - encoding: d ∈ ℤ≥0 → d ≥ 1; reason: the scaled basis (4.10) is not a basis at d = 0 when cc(D) < n
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Lemma 6.4, p. 43

import Definitions.hex_e3.hex_6b.Def_FoxmanQFT_Section6

namespace FoxmanQFT

open SemisimpleQFT Matrix

/-- Lemma 6.4 (arXiv:2605.05337v2, p. 43). Let `G` be a subalgebra adapted system of Fourier bases
along a chain of diagram algebras `level 0 ⊆ level 1 ⊆ …` (parameter `d ≥ 1`); this covers the
chains of Section 5.3. For consecutive members `C ⊆ A` (levels `t`, `t + 1`) and every `c ∈ C`
(coordinates `v` in the scaled diagram basis of `C`, the same element of `A` having the same
coordinates on `B(C) ⊆ B(A)`): `E(A, C) · F̃T_C|c⟩ = F̃T_A|c⟩`. As a consequence, for
`B ⊆ C ⊆ A` (levels `t ≤ t' ≤ t''`), `E(A, C) E(C, B) = E(A, B)`. -/
theorem lemma_6_4 {n m d : ℕ} {level : ℕ → Set (Diagram n)} {V : Type} [Finite V]
    {B : Bratteli V} (hd : 0 < d) (hmono : ∀ t, level t ⊆ level (t + 1))
    (G : ChainGT m level d B) :
    (∀ (t : ℕ) (ht : t + 1 ≤ m) (v : level t → ℂ),
      embedE G t (t + 1) (Nat.le_succ t) ht *ᵥ
          ((G.F t (by omega)).FTtilde (diagBasis (level t) d) *ᵥ v) =
        (G.F (t + 1) ht).FTtilde (diagBasis (level (t + 1)) d) *ᵥ extendCoords v) ∧
    (∀ (t t' t'' : ℕ) (h1 : t ≤ t') (h2 : t' ≤ t'') (h3 : t'' ≤ m),
      embedE G t' t'' h2 h3 * embedE G t t' h1 (h2.trans h3) =
        embedE G t t'' (h1.trans h2) h3) := by sorry

end FoxmanQFT
