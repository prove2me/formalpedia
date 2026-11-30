-- Prove2me | Theorems.hex_ca.hex_ed.Thm_STOC2027BoolCSP_Approximation_Raw_factor_polytime
-- name    : STOC2027BoolCSP.Approximation.Raw.factor_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:33:34.79194+00:00
-- url     : https://prove2.me/theorems/caedda2e-7527-5dbd-93f4-69ca566d6bb7
-- title:
--   Score factor of Lemma 7.2 in polynomial time
-- statement:
--   The rational score factor of Lemma 7.2 is computed in polynomial time.
--
--   Fix $k \ge 5$. There is a map $f$ from pairs (raw rational matrix, rational) to raw rational matrices, computable in polynomial time by a multi-tape Turing machine, such that for every $N$, every rational $N \times N$ matrix $B$ that is positive semidefinite with unit diagonal, and every rational $0 < \mu \le 1$,
--   $$f(\mathrm{rows}(B), \mu) = \mathrm{rows}\big(\tilde A_{k}(B,\mu)\big),$$
--   where $\tilde A_k(B,\mu)$ is the explicit rational approximation of the square root of the score covariance used in Lemma 7.2 (Machin's formula for $\pi$, a truncated binomial series for $\sqrt{1-x}$, and a rational square root of $N$).
--
--   This is the running-time half of Lemma 7.2.
--
--   **Formalization Note** Raw data and encodings are those of `STOC2027BoolCSP_Approximation_RawDataU`; the factor is `scoreFactor k N B μ`.
-- source:
--   Approximation and Even Arity Hardness for Boolean Constraint Satisfaction (mission resource paper), Section 7 (Implementation, pp. 12-16)

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline
import Definitions.hex_c2.hex_e7.Def_STOC2027BoolCSP_Approximation_SDPSolver
import Definitions.hex_09.hex_ea.Def_STOC2027BoolCSP_Approximation_ScoreFactor
import Definitions.hex_82.hex_92.Def_STOC2027BoolCSP_Approximation_Sampler
import Definitions.hex_e2.hex_4f.Def_STOC2027BoolCSP_Approximation_RawDataU

namespace STOC2027BoolCSP.Approximation.Raw

open Turing.MultiTapeTM

/-- The rational score factor of Lemma 7.2 is computed in polynomial time on raw data. -/
theorem factor_polytime (k : ℕ) (hk : 5 ≤ k) :
    ∃ f : RawMat × ℚ → RawMat,
      ComputableInPolyTime f (encPair encRawMat Encoding.encRat) encRawMat ∧
      ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℚ), (ratToReal B).PosSemidef → (∀ i, B i i = 1) →
        ∀ μ : ℚ, 0 < μ → μ ≤ 1 → f (rawMat B, μ) = rawMat (scoreFactor k N B μ) := by sorry

end STOC2027BoolCSP.Approximation.Raw
