-- Prove2me | Theorems.hex_64.hex_4e.Thm_DistMonogamy_lemma_6
-- name    : DistMonogamy.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:51:25.053762+00:00
-- url     : https://prove2.me/theorems/644e43ba-39c3-5498-828e-49ead6ac41a6
-- title:
--   Lemma 6 (monotonicity under pre-processing): $(\mathcal E\otimes\mathrm{id}_B)(\rho_{AB})$ is $(p,q)$-extendible for every CP $\mathcal E$ with $\operatorname{Tr}\mathcal E(\rho_A)=1$
-- statement:
--   Let $1\le q\le p$. If a state $\rho_{AB}$ is $(p,q)$-extendible, then so is $(\mathcal E\otimes\mathrm{id}_B)(\rho_{AB})$ for every completely positive (not necessarily trace-preserving) linear map $\mathcal E:A\to R$ with $\operatorname{Tr}\mathcal E(\rho_A)=1$, where $\rho_A=\operatorname{Tr}_B\rho_{AB}$.
--
--   Differences from the source:
--   - reading: Definition 2: (p,q)-extendible 'with p ≥ q', processed q-subsets S ⊆_q [p+q] → 1 ≤ q and q ≤ p; reason: Definition 2 is stated for p ≥ q, and its q-subsets are the processed groups of extension systems, so q ≥ 1 (the paper's k-extendibility is the case (k−1, 1))
--   - encoding: (p,q)-extension with arbitrary finite-dimensional B_i (Definition 2) → PQExtendible with B_i = ℂ^{m i}, m arbitrary; reason: every finite-dimensional system is ℂ^m for some m
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Lemma 6, p. 3

import Mathlib
import Definitions.hex_5d.hex_a2.Def_DistMonogamy_Extendible

set_option autoImplicit false

open MatrixMap

namespace DistMonogamy

/-- Lemma 6 (Monotonicity under pre-processing), arXiv:2607.08591v2, p. 3. If a state `ρ_{AB}`
is `(p,q)`-extendible, then so is `(ℰ ⊗ id_B)(ρ_{AB})` for every completely positive map
`ℰ : A → R` (not necessarily trace preserving) with `Tr ℰ(ρ_A) = 1`, `ρ_A = Tr_B ρ_{AB}`. -/
theorem lemma_6 (p q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) {A B R : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] (ρ : Matrix (A × B) (A × B) ℂ)
    (hρ : PQExtendible p q ρ) (ℰ : MatrixMap A R ℂ) (hℰ : ℰ.IsCompletelyPositive)
    (htr : (ℰ (traceOutRight ρ)).trace = 1) :
    PQExtendible p q ((ℰ ⊗ₖₘ MatrixMap.id B ℂ) ρ) := by sorry

end DistMonogamy
