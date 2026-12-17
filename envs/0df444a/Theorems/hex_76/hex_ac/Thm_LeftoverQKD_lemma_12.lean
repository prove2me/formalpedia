-- Prove2me | Theorems.hex_76.hex_ac.Thm_LeftoverQKD_lemma_12
-- name    : LeftoverQKD.lemma_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:23.788744+00:00
-- url     : https://prove2.me/theorems/76ac71ab-3b1e-5bef-b02f-ac738526c43f
-- title:
--   Lemma 12 — exact sampling tail: $\varepsilon_{\mathrm{pe}}(\nu)=\Pr[\mathrm{Hyper}(m,a+b,k)\le a]$, attained by every pattern of weight $a+b$
-- statement:
--   Let $m=k+n$ with $k,n\ge1$, let $0<Q_{\mathrm{tol}}<Q_{\mathrm{tol}}+\nu<1/2$, and put $a=\lceil kQ_{\mathrm{tol}}\rceil-1$, $b=\lceil n(Q_{\mathrm{tol}}+\nu)\rceil$ (C1). For a uniform $k$-subset $\Pi$ independent of a binary error pattern $z$:
--
--   1. $\varepsilon_{\mathrm{pe}}(\nu)=\Pr[\mathrm{Hyper}(m,a+b,k)\le a]$ (C2);
--   2. the maximum in (15) is attained by every pattern $z$ with exactly $a+b$ errors: $\Pr_\Pi[\text{failure}]=\varepsilon_{\mathrm{pe}}(\nu)$.
--
--   Differences from the source:
--   - encoding: $\Pr[\mathrm{Hyper}(m,s,k)\le a]$ → `hyperCDF k n s a`: the probability that the uniform $k$-subset contains at most $a$ of the rounds $\{i<s\}$; reason: this is the hypergeometric law by definition; the choice of the $s$ marked rounds does not affect it
--   - encoding: $a=\lceil kQ_{\mathrm{tol}}\rceil-1$, $b=\lceil n(Q_{\mathrm{tol}}+\nu)\rceil$ → `(Int.ceil (k * Qtol) - 1).toNat`, `(Int.ceil (n * (Qtol + ν))).toNat`; reason: both integers are $\ge0$ under the hypotheses ($k\ge1$, $Q_{\mathrm{tol}}>0$), so `toNat` changes nothing
-- source:
--   Tan, Regula, Tomamichel, Making the most of leftovers: Improved privacy amplification for quantum key distribution, arXiv:2609.38306v1, Lemma 12, p. 24

import Mathlib
import Definitions.hex_25.hex_19.Def_LeftoverQKD_Sampling

open scoped ENNReal

set_option autoImplicit false

namespace LeftoverQKD

/-- **Lemma 12** (Exact test and sampling tails; arXiv:2609.38306v1, p. 24). Let `m = k + n` with
`k, n ≥ 1`, let `0 < Q_tol < Q_tol + ν < 1/2`, and put `a = ⌈k Q_tol⌉ − 1`, `b = ⌈n(Q_tol + ν)⌉`
(C1). For a uniform `k`-subset `Π` independent of a binary error pattern `z`:

(i) `ε_pe(ν) = Pr[Hyper(m, a + b, k) ≤ a]` (C2);

(ii) the maximum in (15) is attained by every pattern with exactly `a + b` errors. -/
theorem lemma_12 (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (Qtol ν : ℝ) (hQ : 0 < Qtol)
    (hν : Qtol < Qtol + ν) (hhalf : Qtol + ν < 1 / 2) :
    epsPe k n Qtol ν =
        hyperCDF k n ((Int.ceil ((k : ℝ) * Qtol) - 1).toNat +
          (Int.ceil ((n : ℝ) * (Qtol + ν))).toNat) (Int.ceil ((k : ℝ) * Qtol) - 1).toNat ∧
    ∀ z : Fin (k + n) → Bool,
      (Finset.univ.filter fun i => z i = true).card =
          (Int.ceil ((k : ℝ) * Qtol) - 1).toNat + (Int.ceil ((n : ℝ) * (Qtol + ν))).toNat →
        failProb k n Qtol ν z = epsPe k n Qtol ν := by sorry

end LeftoverQKD
