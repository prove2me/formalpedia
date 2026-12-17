-- Prove2me | Theorems.hex_9c.hex_db.Thm_Erdos4_maynard_bv_short_interval
-- name    : Erdos4.maynard_bv_short_interval
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:40:37.405051+00:00
-- url     : https://prove2.me/theorems/9cdb55f6-1eed-514b-8f9f-f07ed2a32c34
-- title:
--   Short-interval arithmetic-progression remainder from Bombieri–Vinogradov
-- statement:
--   For every real $\theta<1/2$ and real $A>0$, there is $C>0$ such that for all naturals $x,y$ with $2<x\le y$ and $2<y$, the sum over $1\le q\le\lfloor x^\theta\rfloor$ of the unit-residue interval errors
--
--   $$
--   \sup_{(a,q)=1}\left|(\pi(y;q,a)-\pi(x;q,a))
--   -\frac{\pi(y)-\pi(x)}{\varphi(q)}\right|
--   $$
--
--   is at most $Cx/(\log x)^A+Cy/(\log y)^A$. This is an endpoint-interval consequence of Bombieri–Vinogradov, not the stronger uniform supremum over all smaller cutoffs.
-- source:
--   James Maynard, Large gaps between primes, https://arxiv.org/pdf/1408.5110v2, proof of Lemma 7, equations (6.26)–(6.28)

import Mathlib
import Definitions.hex_cf.hex_7f.Def_EH_Basic

open Finset Real
open ElliottHalberstam

theorem Erdos4.maynard_bv_short_interval {θ A : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x y : ℕ, 2 < x → 2 < y → x ≤ y →
      ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊,
        (⨆ a : (ZMod q)ˣ,
          |((ElliottHalberstam.primeCountingMod y q a : ℝ) -
              (ElliottHalberstam.primeCountingMod x q a : ℝ)) -
            (((Nat.primeCounting y : ℝ) - (Nat.primeCounting x : ℝ)) /
              (q.totient : ℝ))|) ≤
        C * x / Real.log x ^ A + C * y / Real.log y ^ A := by
  sorry
