-- Prove2me | Theorems.hex_79.hex_12.Thm_TransvCZAlmostGood_lemma_4_7
-- name    : TransvCZAlmostGood.lemma_4_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:24.648222+00:00
-- url     : https://prove2.me/theorems/7912efe7-cac6-514c-9805-c027e54ef941
-- title:
--   Lemma 4.7 — extension of local data from the full lines in 3D under (4.75)
-- statement:
--   Fix $\nu\in(0,1)$ and $\epsilon>0$ with
--   $$23\epsilon+4\sqrt{6\epsilon}+(18\epsilon)^{1/3}+\sqrt{2\epsilon}\le\nu.\tag{4.75}$$
--   For all sufficiently large $n$, every finite field $\mathbb F_q$ of characteristic $2$ and all evaluation sets obtained in Lemma 4.5, with $m=\lfloor\nu n\rfloor$ and $C_j=\mathrm{RS}_q(\{x_{j,a}\},m)$: for every $\epsilon$-closed $M\subseteq[n]^3$, every local data on the full lines $L(M)$ (Definition 2.19) extends to a global codeword of $C_1\otimes C_2\otimes C_3$.
--
--   Differences from the source:
--   - reading: "evaluation sets obtained in Lemma 4.5" → distinct evaluation sets with the conclusions of Lemma 4.5 and of Lemma 4.2 on each pair of coordinates, for every degree bound m' ≤ m (`Lemma45Sets`); reason: the proof of Lemma 4.5 (p. 22–23) chooses the sets to satisfy both conclusions with the Vandermonde row sizes, hence the polynomial degrees, controlled by ϵ, and the proof of Lemma 4.7 uses both with these lower degrees ((4.93), (4.95), (4.99), (4.105), pp. 28–29)
--   - reading: m = νn (roundings omitted) → m = ⌊νn⌋; reason: Theorem 1.2 sets m_i = ⌊ν_i n⌋
--   - encoding: extend local data from L(M) to C_1 ⊗ C_2 ⊗ C_3 → Extendable (lineUnion M) (the union of the full lines); reason: the full lines of the union are exactly L(M)
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Lemma 4.7, eq. (4.75), p. 26

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid

namespace TransvCZAlmostGood

open RandProdExp.TwoSided in
/-- Lemma 4.7: for fixed `ν ∈ (0,1)`, `ϵ` satisfying (4.75) and sufficiently large `n`, for evaluation
sets obtained in Lemma 4.5 (with `m = ⌊νn⌋`), local data on the full lines `L(M)` of any `ϵ`-closed
`M ⊆ [n]^3` extend to a codeword of `C_1 ⊗ C_2 ⊗ C_3`. -/
theorem lemma_4_7 (ν : ℝ) (hν0 : 0 < ν) (hν1 : ν < 1) (ε : ℝ) (hε : 0 < ε) (hcond : Cond475 ε ν) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (F : Type) [Field F] [Fintype F] [CharP F 2] (x : Fin 3 → Fin n → F),
      (∀ j, Function.Injective (x j)) → Lemma45Sets x ⌊ν * n⌋₊ →
      ∀ M : Set (Fin 3 → Fin n), EpsClosed ε M →
        Extendable (lineUnion M) (fun j => rsCode (x j) ⌊ν * n⌋₊) := by sorry

end TransvCZAlmostGood
