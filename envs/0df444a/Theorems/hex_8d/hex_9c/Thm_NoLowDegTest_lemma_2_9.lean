-- Prove2me | Theorems.hex_8d.hex_9c.Thm_NoLowDegTest_lemma_2_9
-- name    : NoLowDegTest.lemma_2_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:12.641509+00:00
-- url     : https://prove2.me/theorems/8d9cdb66-77bf-5aa6-80af-c79191f3d378
-- title:
--   Lemma 2.9 — code dephasing is the pinching by the syndrome projections $\Pi^V_s$
-- statement:
--   Let $q$ be prime, $V\le\mathbb F_q^n$ a linear code and $M\in\mathbb F_q^{\ell\times n}$ a generator matrix of $V$ (its rows span $V$). For $s\in\mathbb F_q^\ell$ let $\Pi^V_s$ be the projection onto $\mathrm{span}\{|a_1,\dots,a_t\rangle:M(\sum_j\delta_{a_j})=s\}$. Then for every $n^t\times n^t$ matrix $\sigma$ (in particular every state), $\mathcal Z^t_V(\sigma)=\sum_{s\in\mathbb F_q^\ell}\Pi^V_s\sigma\Pi^V_s$.
--
--   Differences from the source:
--   - encoding: [n] and F_q^n → a finite index type ι and F_q^ι (n = |ι|; the empty index type is admitted, where the statement holds trivially); reason: same objects with n = |ι|
--   - generalization: generator matrix M ∈ F_q^{ℓ×n} of V and an n^t-dimensional state σ → any M whose rows span V (rows need not be independent) and any matrix σ; reason: the identity is linear in σ and its proof uses only ker M = V^⊥; states and basis matrices are special cases
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Lemma 2.9, p. 9

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Lemma 2.9, arXiv:2608.00265v1, p. 9 (dephasing as projections): for a linear code `V` with
generator matrix `M ∈ F_q^{ℓ×n}` and every `n^t × n^t` matrix `σ` (in particular every state),
`Z^t_V(σ) = ∑_{s ∈ F_q^ℓ} Π^V_s σ Π^V_s`. -/
theorem lemma_2_9 {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (V : Submodule (ZMod q) (ι → ZMod q)) (ℓ : ℕ) (M : Matrix (Fin ℓ) ι (ZMod q))
    (hM : IsGenMatrix M V) (t : ℕ) (σ : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    dephase V t σ = ∑ s : Fin ℓ → ZMod q, synProj M t s * σ * synProj M t s := by sorry

end NoLowDegTest
