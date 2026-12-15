-- Prove2me | Theorems.hex_d1.hex_76.Thm_MayersUSQC_lemma_1
-- name    : MayersUSQC.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:50.833615+00:00
-- url     : https://prove2.me/theorems/d176f66f-4d6d-513f-8de7-cbeb1d746d77
-- title:
--   Lemma 1 — $\mathcal P\Rightarrow_\xi\mathcal N_\sigma$ and $m\le m^{\max}$ give $f$-privacy with $f=m^{\max}\xi+\sigma/\ln2$
-- statement:
--   Let $p$ be the joint law of Eve's view $v$ and the key $k\in\{0,1\}^{m(v)}$, let the validation result $\mathcal P$ be a function of the view, and assume (Section 2.4) that $m(v)=0$ whenever $\mathcal P(v)$ fails. Let $\sigma>0$, $\xi>0$, $m^{\max}>0$. If (1) $m(v)\le m^{\max}$ for every $v$ and (2) $\mathcal P\Rightarrow_\xi\mathcal N_\sigma$, i.e. $\Pr(\mathcal P\wedge\neg\mathcal N_\sigma)\le\xi$, then
--   $$\sum_mp(m)\,(m-H_m(k|v))\le m^{\max}\xi+\sigma/\ln2 .$$
--
--   Differences from the source:
--   - encoding: the protocol is f-private (the bound for every strategy of Eve) → the bound for an arbitrary joint law p of (v, k) satisfying (1) and (2); reason: the hypotheses are per strategy; applied to the law of each strategy this is the paper's conclusion
--   - reading: the convention of Section 2.4 (when the test fails, m = 0 and k is the null string) → hypothesis ∀ v, ¬𝒫(v) → m(v) = 0; reason: a standing convention of the paper, used in the proof (pp. 356–357)
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Lemma 1, p. 356

import Mathlib
import Definitions.hex_cb.hex_a5.Def_MayersUSQC_Privacy

namespace MayersUSQC

/-- arXiv:quant-ph/9802025 (J. ACM 48(3) text), Lemma 1 (p. 356): for every `σ > 0`, `ξ > 0` and
`m^max > 0`, if (1) `m(v) ≤ m^max` for every view `v` and (2) `𝒫 ⇒_ξ 𝒩_σ`, then the protocol is
`f`-private with `f = m^max ξ + σ/ln 2`.

The protocol under one strategy of Eve is given by the joint law `p` of Eve's view `v` and the key
`k ∈ {0,1}^{m(v)}`; the validation result `𝒫` is a function of the view and, by the convention of
Section 2.4, the key is the null string (`m(v) = 0`) when the test fails. `𝒩_σ` is the event that
`v` is `σ`-informative about `k` (Definition 3). The conclusion is Eq. (1) for this law; since the
hypotheses are about an arbitrary law, it holds for every strategy of Eve. -/
theorem lemma_1 {V : Type*} {m : V → ℕ} (p : KeyView V m → ℝ) (hp : IsKeyViewLaw p)
    (P : V → Prop) (hnull : ∀ v, ¬ P v → m v = 0) (σ ξ : ℝ) (mmax : ℕ)
    (hσ : 0 < σ) (hξ : 0 < ξ) (hmmax : 0 < mmax)
    (h1 : ∀ v, m v ≤ mmax)
    (h2 : probEvent p (fun x => P x.1 ∧ ¬ IsInformative p σ x) ≤ ξ) :
    privacySum p ≤ (mmax : ℝ) * ξ + σ / Real.log 2 := by sorry

end MayersUSQC
