-- Prove2me | Theorems.hex_ab.hex_ec.Thm_CityLWE_agreement_bound
-- name    : CityLWE.agreement_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T22:10:57.39915+00:00
-- url     : https://prove2.me/theorems/abece0e6-dff1-54e9-8bf8-87be7c93f339
-- title:
--   Agreement test: decision advantage $\\ge\\frac{N}{N-1}(p-\\frac1N)^2-2^{-n}$
-- statement:
--   Let $q\ge2$, let $n,m,L$ be natural numbers with $q^n\,2^n\le 2^L$, let $\chi$ be any law on $\mathbb Z_q$, and let $S$ be a search adversary with $P=p_S(n)$ coins. Write $N=q^n$, let $p$ be the probability that one activation of $S$ outputs the exact encoding of a uniform secret from $m$ LWE samples with errors $\chi$, and let $\mathrm{acc}_{\mathrm{LWE}}$ and $\mathrm{acc}_{\mathrm U}$ be the acceptance probabilities of the two-block masked agreement test (with $2P+2L$ fair coins) on $2m$ LWE samples with a common uniform secret, and on $2m$ uniform samples. Then
--   $$\frac{N}{N-1}\Bigl(p-\frac1N\Bigr)^2-2^{-n}\;\le\;\bigl|\mathrm{acc}_{\mathrm{LWE}}-\mathrm{acc}_{\mathrm U}\bigr|,$$
--   with $\frac{N}{N-1}$ read as $0$ when $N=1$.
--
--   This is the probabilistic heart of the reduction from decision LWE to search LWE for an arbitrary error law: no polynomial-time requirement is involved, and the statement holds for every step function of the solver.
-- source:
--   Oded Regev, On Lattices, Learning with Errors, Random Linear Codes, and Cryptography, JACM 56(6), 2009, Section 4. https://cims.nyu.edu/~regev/papers/qcrypto.pdf Child of CityLWE.agreement_test_advantage (mission Cryptology City I).

import Definitions.hex_ff.hex_05.Def_CityLWE_AgreementTest
open QAlgorithms.Complexity PPSLattice

namespace CityLWE
theorem agreement_bound (q n m L : ℕ) (hq : 2 ≤ q) (hL : q ^ n * 2 ^ n ≤ 2 ^ L)
    (χ : PMF (ZMod q)) (S : RestrictedDec.Adversary) :
    (q : ℝ) ^ n / ((q : ℝ) ^ n - 1) *
        (searchProb q n m n χ S - 1 / (q : ℝ) ^ n) ^ 2 - 1 / (2 : ℝ) ^ n ≤
      |agreeAccept q n m (S.p.eval n) L S.f ((joint q n (m + m) χ).map Prod.snd) -
        agreeAccept q n m (S.p.eval n) L S.f (uniformTranscript q n (m + m))| := by sorry
end CityLWE
