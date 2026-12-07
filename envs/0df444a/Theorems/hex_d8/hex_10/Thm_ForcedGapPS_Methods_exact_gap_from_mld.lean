-- Prove2me | Theorems.hex_d8.hex_10.Thm_ForcedGapPS_Methods_exact_gap_from_mld
-- name    : ForcedGapPS.Methods.exact_gap_from_mld
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:38.439124+00:00
-- url     : https://prove2.me/theorems/d810bcd7-01be-5d98-905e-619b1c8aa588
-- title:
--   Main result (Methods, PDF 2-3) — the Exact Gap from $1+K$ MLD invocations
-- statement:
--   Let $(H,A,p)$ be a decoding problem with $H\in\mathbb F_2^{M\times N}$, $A\in\mathbb F_2^{K\times N}$, $K\ge1$, $p\in[0,1/2)^N$, let $\sigma\in\mathbb F_2^M$ be a syndrome and $\lambda^*$ a most-likely logical class (a maximizer of $\mathbb P_L$). For $i=1,\dots,K$ let $\sigma^{(i)}=(\sigma,1-\lambda^*_i)$ and let $\mathbb P_L^{(i)}$ be the class probabilities of the modified instance $(H^{(i)},A,p,\sigma^{(i)})$. Then:
--
--   1. for each $i$ and every class $\lambda$,
--   $$\mathbb P_L^{(i)}[\lambda]=\mathbb P_L[\lambda]\,\mathbf 1[\lambda_i\ne\lambda^*_i],$$
--   so the MLD value $\max_\lambda\mathbb P_L^{(i)}[\lambda]$ of the modified instance is $\mathbb P_L[\lambda^{*i}]=\max\{\mathbb P_L[\lambda]:\lambda_i\ne\lambda^*_i\}$; and every most-likely class $\hat\lambda$ of the modified instance that contains a correction $e$ with $H^{(i)}\cdot e=\sigma^{(i)}$ (a class from which MLD returns a correction) satisfies $\hat\lambda_i\ne\lambda^*_i$ and $\mathbb P_L[\hat\lambda]=\mathbb P_L[\lambda^{*i}]$;
--   2. $\mathbb P_L[\lambda^{**}]=\max_{i=1,\dots,K}\mathbb P_L[\lambda^{*i}]$;
--   3. consequently
--   $$\text{Exact Gap}=\log\mathbb P_L[\lambda^*]-\log\mathbb P_L[\lambda^{**}]=\log\Big(\max_\lambda\mathbb P_L[\lambda]\Big)-\log\Big(\max_{i=1,\dots,K}\ \max_\lambda\mathbb P_L^{(i)}[\lambda]\Big),$$
--   so the Exact Gap is determined by the outputs of one MLD invocation on the baseline problem and $K$ MLD invocations on the modified problems, instead of $2^K$.
--
--   **Formalization Note** Logarithms are extended-real valued with $\log 0=-\infty$.
--
--   Differences from the source:
--   - encoding: K logical observables (K = 0 not excluded explicitly) → hypothesis 0 < K; reason: for K = 0 there is a single logical class and λ** does not exist; the hypothesis only excludes this undefined case
--   - encoding: Exact Gap = log P_L[λ*] − log P_L[λ**] (real logarithms) → EReal with log 0 = −∞ (ENNReal.log); Exact Gap = +∞ if P_L[λ**] = 0 < P_L[λ*], and −∞ if P_L ≡ 0; reason: p_j = 0 is allowed and σ may lie outside the range of H, so class probabilities can vanish; the values agree with the paper wherever its expression is defined
--   - reading: λ* = argmax P_L[λ], λ** the second most-likely class, λ*i the most-likely class among those differing from λ* in bit i → λ* any maximizer of P_L (ties allowed); P_L[λ**] := max{P_L[λ] : λ ≠ λ*}, P_L[λ*i] := max{P_L[λ] : λ_i ≠ λ*_i}; reason: the paper uses only the values P_L[λ**], P_L[λ*i]; defining them as maxima makes them independent of tie-breaking
--   - reading: by running MLD on the modified instance we obtain a correction from L^(i) = λ*i → every class λ̂ maximizing the modified class probability and containing a correction e with H^(i)·e = σ^(i), A·e = λ̂ satisfies λ̂_i ≠ λ*_i and P_L[λ̂] = P_L[λ*i]; reason: MLD returns a correction, so the returned class contains one; without that condition the claim fails when every complementary class has probability 0 (then every class maximizes P_L^(i))
--   - reading: "this computation required … just 1 invocation on the baseline problem plus K invocations on modified problems" → the Exact Gap equals an expression in the baseline MLD value and the K modified MLD values; reason: the count 1 + K is the number of MLD values the identity uses; no complexity statement is made
--   - generalization: a decoding instance is a syndrome σ ∈ F_2^M with an unobserved fault configuration f, H·f = σ (PDF 2) → every syndrome σ ∈ 𝔽₂^M (no f with H·f = σ required); reason: the statement does not use f; restricted to syndromes σ = H·f it is the paper's claim, and the paper itself considers syndromes inconsistent with the model (footnote 3)
-- source:
--   Wills, Yoder, Chuang, Forced Gap Post-Selection for Quantum LDPC Codes and their Operations, arXiv:2605.20346v2, Main result, Methods, PDF 2-3 (Exact Gap from 1 + K MLD invocations)

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem

open Matrix

namespace ForcedGapPS.Methods

/-- Main result, Methods (arXiv:2605.20346v2, PDF 2-3): the Exact Gap from `1 + K` MLD invocations.
Let `K ≥ 1`, `σ ∈ 𝔽₂^M`, `λ*` a most-likely logical class, and `σ^(i) = (σ, 1 - λ*_i)`.

1. For each `i`, the modified instance `(H^(i), A, p, σ^(i))` has class probabilities
   `P_L^(i)[λ] = P_L[λ]·1[λ_i ≠ λ*_i]`; its MLD value `max_λ P_L^(i)[λ]` is `P_L[λ*i]`; and every
   class `λ̂` that maximizes `P_L^(i)` and contains a correction `e` consistent with `σ^(i)`
   satisfies `λ̂_i ≠ λ*_i` and `P_L[λ̂] = P_L[λ*i]`.
2. `P_L[λ**] = max_{i=1,…,K} P_L[λ*i]`.
3. Exact Gap `= log P_L[λ*] - log P_L[λ**]` equals the logarithm of the baseline MLD value minus the
   logarithm of the largest of the `K` modified MLD values (in `EReal`, `log 0 = -∞`). -/
theorem exact_gap_from_mld {M N K : ℕ} (hK : 0 < K) (D : DecodingProblem M N K)
    (σ : Fin M → ZMod 2) (lstar : Fin K → ZMod 2) (hstar : D.IsMostLikelyClass σ lstar) :
    (∀ i : Fin K,
      (∀ lam : Fin K → ZMod 2,
        (D.modified i).classProb (appendBit σ (1 - lstar i)) lam =
          if lam i ≠ lstar i then D.classProb σ lam else 0) ∧
      (D.modified i).mldValue (appendBit σ (1 - lstar i)) = D.compValue σ lstar i ∧
      (∀ (lhat : Fin K → ZMod 2) (e : Fin N → ZMod 2),
        (D.modified i).IsMostLikelyClass (appendBit σ (1 - lstar i)) lhat →
        (D.modified i).H *ᵥ e = appendBit σ (1 - lstar i) → D.A *ᵥ e = lhat →
          lhat i ≠ lstar i ∧ D.classProb σ lhat = D.compValue σ lstar i)) ∧
    D.secondValue σ lstar = (⨆ i : Fin K, D.compValue σ lstar i) ∧
    D.exactGap σ lstar =
      DecodingProblem.elog (D.mldValue σ) -
        DecodingProblem.elog
          (⨆ i : Fin K, (D.modified i).mldValue (appendBit σ (1 - lstar i))) := by sorry

end ForcedGapPS.Methods
