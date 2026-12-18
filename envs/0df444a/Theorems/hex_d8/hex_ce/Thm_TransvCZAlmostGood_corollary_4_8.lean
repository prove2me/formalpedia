-- Prove2me | Theorems.hex_d8.hex_ce.Thm_TransvCZAlmostGood_corollary_4_8
-- name    : TransvCZAlmostGood.corollary_4_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:29.519504+00:00
-- url     : https://prove2.me/theorems/d8ce10ca-5f0c-5f21-83e0-eb2e8584d918
-- title:
--   Corollary 4.8 — 3D extendability and $\rho(C_1^\perp,C_2^\perp,C_3^\perp)\ge\epsilon^3/(3(2^3+1)^3)$
-- statement:
--   Fix $\nu\in(0,1)$ and $\epsilon>0$ satisfying (4.75). For all sufficiently large $n$, every finite field of characteristic $2$ and all evaluation sets obtained in Lemma 4.5 (with $m=\lfloor\nu n\rfloor$):
--   1. every $\epsilon$-closed $M\subseteq[n]^3$ is extendable for $C_1\otimes C_2\otimes C_3$;
--   2. $$\rho(C_1^\perp,C_2^\perp,C_3^\perp)\ge\frac{\epsilon^3}{3(2^3+1)^3}.\tag{4.112}$$
--
--   Here $\epsilon$ depends only on $\nu$; this is the three-dimensional case of Theorem 1.2.
--
--   Differences from the source:
--   - reading: "evaluation sets in Lemma 4.5" → `Lemma45Sets` as in Lemma 4.7; reason: as in Lemma 4.7
--   - reading: m = νn → m = ⌊νn⌋; reason: as in Lemma 4.7
--   - encoding: ρ(C_1,…,C_t) ≥ v → IsProductExpanding v (C_1,…,C_t); reason: ρ(·) is the largest ρ for which the codes are ρ-product-expanding (the maximum exists over a finite field), so ρ ≥ v iff v-product-expanding
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Corollary 4.8, eq. (4.112), pp. 30–31

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid

namespace TransvCZAlmostGood

open RandProdExp.TwoSided in
/-- Corollary 4.8: under (4.75), for sufficiently large `n`, every `ϵ`-closed `M ⊆ [n]^3` is
extendable for `C_1 ⊗ C_2 ⊗ C_3` built on evaluation sets obtained in Lemma 4.5, and
`ρ(C_1^⊥, C_2^⊥, C_3^⊥) ≥ ϵ^3 / (3(2^3+1)^3)` (eq. (4.112)). -/
theorem corollary_4_8 (ν : ℝ) (hν0 : 0 < ν) (hν1 : ν < 1) (ε : ℝ) (hε : 0 < ε)
    (hcond : Cond475 ε ν) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (F : Type) [Field F] [Fintype F] [CharP F 2] (x : Fin 3 → Fin n → F),
      (∀ j, Function.Injective (x j)) → Lemma45Sets x ⌊ν * n⌋₊ →
      (∀ M : Set (Fin 3 → Fin n), EpsClosed ε M →
        Extendable M (fun j => rsCode (x j) ⌊ν * n⌋₊)) ∧
      IsProductExpanding (ε ^ 3 / (3 * (2 ^ 3 + 1) ^ 3))
        (fun j => GoodQLTC.dualCode (rsCode (x j) ⌊ν * n⌋₊)) := by sorry

end TransvCZAlmostGood
