-- Prove2me | Theorems.hex_8c.hex_67.Thm_SmithSmolinAddExt_lemma_10
-- name    : SmithSmolinAddExt.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:15.63068+00:00
-- url     : https://prove2.me/theorems/8c674aba-06a2-5167-b139-f4a618ce1234
-- title:
--   Lemma 10: $C_p(\mathcal N^{BB84}_q)\le H(\frac12-2q(1-q))-H(2q(1-q))$, the BB84 key-rate bound (corrected: $4q(1-q)\le1/2$)
-- statement:
--   For every $q\in[0,1]$ with $4q(1-q)\le1/2$, the private classical capacity of the BB84 channel
--   $$\mathcal N^{BB84}_q(\rho)=(1-q)^2\rho+q(1-q)X\rho X+q(1-q)Z\rho Z+q^2Y\rho Y$$
--   satisfies
--   $$C_p\big(\mathcal N^{BB84}_q\big)\le H\big(\tfrac12-2q(1-q)\big)-H\big(2q(1-q)\big).$$
--   (By the abstract, $C_p(\mathcal N^{BB84}_q)$ is the BB84 key rate with one-way post-processing at quantum bit error rate $q$.)
--
--   Differences from the source:
--   - correction: no range for q → q ∈ [0, 1] with 4q(1 − q) ≤ 1/2; reason: T^BB84_q is degradable only for γ(q) = 4q(1 − q) ≤ 1/2 (PDF p. 5: N^ad_γ 'is degradable as long as γ ≤ 1/2'); for γ ∈ (1/2, 1] the right side H((1 − γ)/2) − H(γ/2) is negative while the left side is ≥ 0 (counterexample q = 1/2: right side H(0) − H(1/2) = −1); q ∈ [0, 1] because q is an error probability
--   - encoding: C_p(N) = lim_n (1/n) C_p^(1)(N^{⊗n}) (Eq. (3)) → Cp N = sup_{n ≥ 1} (1/n) C_p^(1)(N^{⊗n}), C_p^(1) the supremum of Eq. (4) over finite ensembles of pure states and classical channels Fin m → Fin k, with U the canonical isometric extension; reason: C_p^(1)(N^{⊗n}) is superadditive (product ensembles) and at most n log₂|B|, so by Fekete's lemma the limit exists and equals the supremum
-- source:
--   Smith, Smolin, Additive extensions of a quantum channel, arXiv:0712.2471v1, Lemma 10, PDF p. 5

import Mathlib
import Definitions.hex_d0.hex_80.Def_SmithSmolinAddExt_Capacities
import Definitions.hex_39.hex_93.Def_SmithSmolinAddExt_Qubit
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy

/-!
Smith, Smolin, *Additive extensions of a quantum channel*, arXiv:0712.2471v1, Lemma 10, PDF p. 5.
-/

namespace SmithSmolinAddExt

open WildeQIT

/-- **Lemma 10** (arXiv:0712.2471v1, PDF p. 5, Eq. (44), domain corrected; the abstract's BB84
key-rate bound): "`C_p(N^BB84_q) ≤ H(½ − 2q(1 − q)) − H(2q(1 − q))`", where
`N^BB84_q(ρ) = (1 − q)²ρ + q(1 − q)XρX + q(1 − q)ZρZ + q²YρY`. For `q ∈ [0, 1]` with
`4q(1 − q) ≤ 1/2`; for `4q(1 − q) > 1/2` the right side is negative while `C_p ≥ 0`
(at `q = 1/2` it is `−1`). -/
theorem lemma_10 (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hγ : 4 * q * (1 - q) ≤ 1 / 2) :
    Cp (NBB84 q hq) ≤
      WildeQIT.binaryEntropy (1 / 2 - 2 * q * (1 - q)) -
        WildeQIT.binaryEntropy (2 * q * (1 - q)) := by sorry

end SmithSmolinAddExt
