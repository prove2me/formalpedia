-- Prove2me | Theorems.hex_55.hex_29.Thm_GibbsBlockSep_lemma_C2
-- name    : GibbsBlockSep.lemma_C2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:59.018938+00:00
-- url     : https://prove2.me/theorems/5529f22a-fdcd-5bf5-9b3f-856a18a67815
-- title:
--   Lemma C2 — $X^{(k)}(1+cA)X^{(k)\dagger}=\sum_\nu w_\nu\omega^{(\nu)}\otimes(1+c_\nu B_\nu)$ with $\omega^{(\nu)}\succeq((1-\lambda)/2)^k\mathbb 1$, $|c_\nu|\le\delta^{b_\nu}$
-- statement:
--   On an open chain of $n$ qubits, let $A$ be a Pauli string with $\operatorname{supp}A\subseteq[a]$, let $c\in\mathbb R$ with $|c|\le\delta^a$, let $X^{(k)}$ be a QPI with decay $\gamma$ anchored at the site $k$, and suppose $8\gamma\le\delta\le\lambda/7$ with $0<\lambda<1$. Then
--   $$X^{(k)}(\mathbb 1+cA)X^{(k)\dagger}=\sum_{\nu=1}^Jw_\nu\,\omega^{(\nu)}\otimes(\mathbb 1+c_\nu B_\nu)$$
--   for some finite $J$ with:
--   * weights $w_\nu\ge0$;
--   * $\omega^{(\nu)}$ unit-trace product states on the qubits $1,\dots,k$ with $\omega^{(\nu)}\succeq((1-\lambda)/2)^k\mathbb 1$;
--   * $B_\nu$ Pauli strings supported in $[k+1,k+b_\nu]$ for natural numbers $b_\nu$;
--   * real $c_\nu$ with $|c_\nu|\le\delta^{b_\nu}$.
--
--   Differences from the source:
--   - reading: X^{(k)} a QPI with decay γ anchored at k (Definition A1), on the chain of Appendix C → IsQPIChainIn γ k 1 X: the windows [k − ⌊ℓ/2⌋, k + ⌈ℓ/2⌉ − 1] clipped to the open chain [1, n], with k a site, 1 ≤ k ≤ n; reason: Lemma C2 lives on an open chain (it is applied on [2, N] in the proof of Lemma A1, and its proof uses supp P ⊆ [1, k + ⌈ℓ/2⌉ − 1]); the anchor is a site of the chain
--   - encoding: ω ⊗ (1 + c_ν B_ν) with ω on [1, k]; ω ⪰ c1 → (ω ⊗ 1)(1 + c_ν B_ν) with B_ν the identity on [1, k]; ω ⊗ 1 ⪰ c1 on the chain; reason: Lean convention; equivalent as for Lemma C1
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, Lemma C2, p. 11

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
import Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring
import Definitions.hex_a2.hex_a5.Def_GibbsBlockSep_QPI
import Definitions.hex_2a.hex_ca.Def_GibbsBlockSep_Pinning

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace GibbsBlockSep

open Classical
open ThermalMPSChain

/-- Lemma C2 (arXiv:2609.35973v1, p. 11). On the open chain `[1, n]`: let `A` be a Pauli string
supported in `[a]`, `|c| ≤ δ^a`, `X` a QPI with decay `γ` anchored at site `k`, and
`8γ ≤ δ ≤ λ/7` with `0 < λ < 1`. Then `X(1 + cA)X† = ∑_{ν=1}^J w_ν ω^{(ν)} ⊗ (1 + c_ν B_ν)` with
`w_ν ≥ 0`, `ω^{(ν)}` unit-trace product states on `[1, k]` with `ω^{(ν)} ⪰ ((1-λ)/2)^k 1`,
`B_ν` Pauli strings supported in `[k+1, k+b_ν]` and `|c_ν| ≤ δ^{b_ν}`. -/
theorem lemma_C2 (n a k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (A : Fin n → Fin 4) (hA : ∀ i : Fin n, a ≤ i.val → A i = 0) (c δ γ lam : ℝ) (hc : |c| ≤ δ ^ a) (X : Op n) (hX : IsQPIChainIn γ (k : ℤ) 1 X) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hγδ : 8 * γ ≤ δ) (hδlam : δ ≤ lam / 7) :
    ∃ (J : ℕ) (w : Fin J → ℝ) (τ : Fin J → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
      (B : Fin J → Fin n → Fin 4) (b : Fin J → ℕ) (cν : Fin J → ℝ),
      (∀ ν, 0 ≤ w ν) ∧
      (∀ ν, ∀ i : Fin n, i.val < k → IsQubitState (τ ν i)) ∧
      (∀ ν, LoewnerLE (((((1 - lam) / 2) ^ k : ℝ) : ℂ) • (1 : Op n)) (pinnedProd k (τ ν))) ∧
      (∀ ν, ∀ i : Fin n, B ν i ≠ 0 → k ≤ i.val ∧ i.val < k + b ν) ∧
      (∀ ν, |cν ν| ≤ δ ^ b ν) ∧
      X * ((1 : Op n) + ((c : ℝ) : ℂ) • pauliString A) * Xᴴ =
        ∑ ν, ((w ν : ℝ) : ℂ) • (pinnedProd k (τ ν) * ((1 : Op n) + ((cν ν : ℝ) : ℂ) • pauliString (B ν))) := by sorry

end GibbsBlockSep
