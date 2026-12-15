-- Prove2me | Theorems.hex_6b.hex_99.Thm_PhotonicLXEB_lemma_1
-- name    : PhotonicLXEB.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:14:51.736676+00:00
-- url     : https://prove2.me/theorems/6b99c0e2-34d9-548e-b4f6-59a9dc5279a2
-- title:
--   Lemma 1: $\mathbb P_k=\sum_q c_{k,q}\mathbb S_q$ and $\operatorname{Tr}[\mathbb S_q(\rho\otimes\sigma)]=\operatorname{Tr}[\operatorname{Tr}_{n-q}\rho\,\operatorname{Tr}_{n-q}\sigma]$
-- statement:
--   Let $m\ge1$, $n\ge0$.
--
--   (a) For every $0\le k\le n$, the projector $\mathbb P_k$ onto the $\mathbb S_{(2n-k,k)}(\mathbb C^m)$ component of $\mathrm{Sym}^n(\mathbb C^m)^{\otimes2}$ satisfies
--   $$\mathbb P_k=\sum_{q=0}^nc_{k,q}\,\mathbb S_q\qquad(22)$$
--   with the coefficients $c_{k,q}$ of (23) and the bosonic swaps $\mathbb S_q=P_{\mathrm{sym}}^{\otimes2}(\prod_{i=1}^q\mathbb F_{i,i+n})P_{\mathrm{sym}}^{\otimes2}$ (25).
--
--   (b) For every $0\le q\le n$ and all operators $\rho,\sigma$ on $\mathrm{Sym}^n(\mathbb C^m)$ ($P_{\mathrm{sym}}\rho=\rho=\rho P_{\mathrm{sym}}$, likewise $\sigma$),
--   $$\operatorname{Tr}[\mathbb S_q(\rho\otimes\sigma)]=\operatorname{Tr}[\operatorname{Tr}_{n-q}(\rho)\operatorname{Tr}_{n-q}(\sigma)].\qquad(24)$$
--
--   Differences from the source:
--   - reading: S_q is "defined by" (24) for ρ ⊗ σ → S_q is defined by the first-quantized formula (25) and (24) is proved for all operators ρ, σ on Sym^n(ℂ^m); reason: the paper gives both (24) and (25) for the same operator; (25) is the explicit definition, and an operator identity on a spanning set is what "defined by (24)" requires
--   - encoding: Tr_{n−q}: partial trace over (n − q) particles → the published marginal q: trace over the last n − q tensor factors; reason: for operators on Sym^n(ℂ^m) the choice of traced factors does not matter
--   - encoding: P_k, S_q : Sym^n(ℂ^m)^{⊗2} → Sym^n(ℂ^m)^{⊗2} → matrices on (ℂ^m)^{⊗2n} that vanish on the orthogonal complement of Sym^n ⊗ Sym^n; reason: same operators on the subspace; both sides of (22) vanish off it
-- source:
--   arXiv:2604.15258v2, Lemma 1, p. 10

import Mathlib
import Definitions.hex_ed.hex_58.Def_PhotonicLXEB_youngProj
import Definitions.hex_04.hex_24.Def_PhotonicLXEB_swapCoeff
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal

open Matrix ArgmaxDeFinetti.Supplement

namespace PhotonicLXEB

/-- **Lemma 1** (Explicit expression for `P_k`), Kolarovszki, Kaposi, Zimborás, Oszmaniec,
arXiv:2604.15258v2, Lemma 1, Eqs. (22)–(25), p. 10 (restated p. 26).

(a) The orthogonal projector `P_k` onto the `S_{(2n−k,k)}(ℂ^m)` component of `Sym^n(ℂ^m)^{⊗2}`
(defined from Young symmetrizers, `youngProj`) is `P_k = Σ_{q=0}^{n} c_{k,q} S_q` with the
coefficients `c_{k,q}` of Eq. (23) and the bosonic swaps `S_q = P_sym^{⊗2}(∏_{i≤q} F_{i,i+n})P_sym^{⊗2}`
of Eq. (25), for every `0 ≤ k ≤ n`.
(b) `S_q` satisfies the defining identity (24): `Tr[S_q(ρ ⊗ σ)] = Tr[Tr_{n−q}(ρ) Tr_{n−q}(σ)]` for all
operators `ρ, σ` on `Sym^n(ℂ^m)` and `0 ≤ q ≤ n`. -/
theorem lemma_1 (m n : ℕ) (hm : 1 ≤ m) :
    (∀ k : ℕ, k ≤ n →
      youngProj m n k =
        ∑ q ∈ Finset.range (n + 1), ((swapCoeff n k q : ℚ) : ℂ) • bswap m n q) ∧
    (∀ q : ℕ, q ≤ n → ∀ ρ σ : Op m n,
      symProj m n * ρ = ρ → ρ * symProj m n = ρ →
      symProj m n * σ = σ → σ * symProj m n = σ →
      (bswap m n q * otimes ρ σ).trace = (marginal q ρ * marginal q σ).trace) := by sorry

end PhotonicLXEB
