-- Prove2me | Theorems.hex_59.hex_a5.Thm_CityLWE_recovery_bound
-- name    : CityLWE.recovery_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T22:58:36.878037+00:00
-- url     : https://prove2.me/theorems/59a54b05-683e-5975-bf0e-0d794cd18222
-- title:
--   Recovery from a distinguisher with advantage $1/W$ succeeds with probability $\ge 1/(4W)$
-- statement:
--   Let $q$ be a prime, and let $n,m,T,L_b,Q_s,W,P_{\mathrm{tot}}$ be natural numbers satisfying
--   - $q\le Q_s$ and $W\ge1$;
--   - $16\,W m q\le 2^{L_b}$;
--   - $128\,(nq+1)\,W^2\le T$;
--   - $(nQ_s+1)\,T\,(mL_b+p_D(n))\le P_{\mathrm{tot}}$.
--
--   Let $\chi$ be any law on $\mathbb Z_q$, and let $D$ be any distinguisher, with $p_D(n)$ coins per activation. Suppose its decision advantage on $m$ samples at dimension and parameter $n$ is at least $1/W$:
--   $$\Bigl|\Pr[D(A,\,A^{\top}s+e)=1]-\Pr[D(A,u)=1]\Bigr|\ \ge\ \frac1W .$$
--   Here $A\in\mathbb Z_q^{n\times m}$, $s\in\mathbb Z_q^n$ and $u\in\mathbb Z_q^m$ are uniform, and $e\sim\chi^m$. Then the coordinate-guessing recovery algorithm (`recoverProb`), given $T\cdot m$ LWE samples with errors $\chi$ and $P_{\mathrm{tot}}$ fair coins, outputs the secret with probability
--   $$\Pr[\text{recovery}]\ \ge\ \frac{1}{4W}.$$
--
--   This is the probabilistic part of the search-to-decision reduction for prime moduli with an arbitrary error law. No polynomial-time requirement is involved: the statement holds for every step function of $D$.
-- source:
--   Oded Regev, On Lattices, Learning with Errors, Random Linear Codes, and Cryptography, JACM 56(6), 2009, Lemma 4.2. https://cims.nyu.edu/~regev/papers/qcrypto.pdf Child of CityLWE.searchHard_implies_decisionHard (mission Cryptology City I).

import Definitions.hex_4f.hex_e8.Def_CityLWE_RecoveryTest
open QAlgorithms.Complexity PPSLattice

namespace CityLWE
theorem recovery_bound (q n m T Lb Qs W Ptot : ℕ) (hq : q.Prime) (hQs : q ≤ Qs) (hW : 1 ≤ W)
    (hLb : 16 * W * m * q ≤ 2 ^ Lb) (hT : 128 * (n * q + 1) * W ^ 2 ≤ T)
    (χ : PMF (ZMod q)) (D : RestrictedDec.Adversary)
    (hP : (n * Qs + 1) * T * (m * Lb + D.p.eval n) ≤ Ptot)
    (hadv : 1 / (W : ℝ) ≤ decisionAdvantage q n m n χ D) :
    1 / (4 * (W : ℝ)) ≤ recoverProb q n m T Lb Qs W D Ptot χ := by sorry
end CityLWE
