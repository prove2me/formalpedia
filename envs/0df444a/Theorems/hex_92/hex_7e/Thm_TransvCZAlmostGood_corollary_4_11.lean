-- Prove2me | Theorems.hex_92.hex_7e.Thm_TransvCZAlmostGood_corollary_4_11
-- name    : TransvCZAlmostGood.corollary_4_11
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:55.280663+00:00
-- url     : https://prove2.me/theorems/927ec651-1aa8-519b-81c0-55425ab29eb0
-- title:
--   Corollary 4.11 — product expansion of $r$-fold Schur powers and mixtures when $m_i\le n/(2r)$
-- statement:
--   Let $t\ge2$, $r\ge1$, let $C_1,\dots,C_t$ be punctured RS codes on distinct evaluation points with $m_i\le n/(2r)$, let $\epsilon>0$, and suppose every $\epsilon$-closed $M\subseteq[n]^t$ is extendable for $C_1\otimes\cdots\otimes C_t$ (the extendability property of Corollary 4.8). With $c=\epsilon^t/(t(2t+1)^t)$:
--   1. $\rho\big((C_1^{\ast r})^\times,\dots,(C_t^{\ast r})^\times\big)\ge c$ for every choice of $(C_i^{\ast r})^\times\in\{C_i^{\ast r},(C_i^{\ast r})^\perp\}$ (4.116);
--   2. $\rho(D_1,\dots,D_t)\ge c$ for every choice $D_i\in\{C_i,C_i^\perp,C_i^{\ast r},(C_i^{\ast r})^\perp\}$ (4.117).
--
--   These are the local codes of the sheaves in Section 5.3.
--
--   Differences from the source:
--   - reading: "with the extendability property in Corollary 4.8" → every ϵ-closed M ⊆ [n]^t is extendable for C_1 ⊗ ⋯ ⊗ C_t; reason: the property of Corollary 4.8, for general t
--   - reading: ρ(…) > c(ν_i, t) with c depending only on ν_i, t → IsProductExpanding with c = ϵ^t/(t(2t+1)^t), ϵ the extendability parameter (depending only on ν_i, t); reason: c is the Lemma 2.22 bound of Theorem 1.2; strict ρ > c/2 follows
--   - encoding: r-fold Schur product → r ≥ 1; reason: an r-fold product needs at least one factor
--   - reading: ϵ (a small constant) → 0 < ϵ; reason: for ϵ ≤ 0 the only ϵ-closed set is the whole grid and the bounds ϵ^t/… are meaningless; the paper always takes ϵ small and positive
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Corollary 4.11, eqs. (4.116)–(4.117), p. 32

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid

namespace TransvCZAlmostGood

open RandProdExp.TwoSided in
/-- Corollary 4.11: if the punctured RS codes `C_i` have the extendability property (every `ϵ`-closed
set is extendable for `C_1 ⊗ ⋯ ⊗ C_t`) and `m_i ≤ n/(2r)`, then (4.116) every collection
`((C_1^{∗r})^×, …, (C_t^{∗r})^×)` and (4.117) every collection `(D_1, …, D_t)` with
`D_i ∈ {C_i, C_i^⊥, C_i^{∗r}, (C_i^{∗r})^⊥}` is product-expanding with the constant
`c = ϵ^t / (t(2t+1)^t)`. -/
theorem corollary_4_11 {F : Type} [Field F] [Fintype F] [CharP F 2] (t r n : ℕ) (ht : 2 ≤ t)
    (hr : 1 ≤ r) (x : Fin t → Fin n → F) (hx : ∀ i, Function.Injective (x i)) (m : Fin t → ℕ)
    (hm : ∀ i, 2 * r * m i ≤ n) (ε : ℝ) (hε : 0 < ε)
    (hext : ∀ M : Set (Fin t → Fin n), EpsClosed ε M → Extendable M (fun i => rsCode (x i) (m i))) :
    (∀ b : Fin t → Bool, IsProductExpanding (ε ^ t / (t * (2 * t + 1) ^ t))
      (fun i => codeOrDual (b i) (schurPow (rsCode (x i) (m i)) r))) ∧
    ∀ k : Fin t → Fin 4, IsProductExpanding (ε ^ t / (t * (2 * t + 1) ^ t))
      (fun i => ![rsCode (x i) (m i), GoodQLTC.dualCode (rsCode (x i) (m i)),
        schurPow (rsCode (x i) (m i)) r, GoodQLTC.dualCode (schurPow (rsCode (x i) (m i)) r)] (k i)) := by sorry

end TransvCZAlmostGood
