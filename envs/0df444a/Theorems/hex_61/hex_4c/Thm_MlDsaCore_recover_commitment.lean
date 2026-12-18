-- Prove2me | Theorems.hex_61.hex_4c.Thm_MlDsaCore_recover_commitment
-- name    : MlDsaCore.recover_commitment
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:22:45.6945+00:00
-- url     : https://prove2.me/theorems/614cc4a2-c44b-5155-93d7-117daa39bf75
-- title:
--   ML-DSA verifier recovers the signer's commitment w1 from the hint (one honest signing iteration)
-- statement:
--   **The verifier recovers the signer's commitment.** Let $q=2\gamma_2m+1$ with $\gamma_2,m>0$, $d>0$ (the number of dropped bits, $d=13$ in FIPS 204) and $\beta\in\mathbb N$, and let $R_q$ be as in the definition (a commutative $\mathbb Z_q$-algebra with a finite basis). Let $A\in R_q^{k\times\ell}$, $\mathbf s_1\in R_q^\ell$, $\mathbf s_2\in R_q^k$, $\mathbf y\in R_q^\ell$ and $c\in R_q$. Put $\mathbf t=A\mathbf s_1+\mathbf s_2$ (key generation), $(\mathbf t_1,\mathbf t_0)=\mathrm{Power2Round}(\mathbf t)$, $\mathbf w=A\mathbf y$, $\mathbf z=\mathbf y+c\mathbf s_1$ and, for each row $j$, the signer's hint $\mathbf h_j=\mathrm{MakeHint}(-c\mathbf t_{0,j},\,\mathbf w_j-c\mathbf s_{2,j}+c\mathbf t_{0,j})$. Assume the three checks that the signer makes before releasing a signature (Algorithm 7, lines 21 to 28) and the bound on $c\mathbf s_2$: $\|c\mathbf s_{2,j}\|_\infty\le\beta$, every coefficient of $\mathrm{LowBits}(\mathbf w_j-c\mathbf s_{2,j})$ has absolute value below $\gamma_2-\beta$, and $\|c\mathbf t_{0,j}\|_\infty<\gamma_2$, for all rows. Then for every row $j$ and coefficient, the verifier's value
--   $$\mathrm{UseHint}\big(\mathbf h_j,\;(A\mathbf z-c\,\mathbf t_1 2^d)_j\big)=\mathrm{HighBits}(\mathbf w_j),$$
--   the signer's commitment $\mathbf w_1$. The bound $\|c\mathbf s_2\|_\infty\le\beta$ is the consequence of $\|\mathbf s_2\|_\infty\le\eta$ and the weight of the challenge $c$ proved in the ring-multiplication bound; here it is a hypothesis. Limits: correctness of an honest signature, no claim about security, hashing, encodings or the NTT. Both checks are needed: dropping either makes the conclusion fail for some inputs.
-- source:
--   NIST FIPS 204 (Aug 13 2024), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf, Algorithms 6, 7 and 8 (Sections 6.1 to 6.3), Section 7.4 (Algorithms 35 to 40); RFC 9964 Section 4 (JOSE use of Algorithm 2)

import Mathlib
import Definitions.hex_f3.hex_70.Def_MlDsaCore

namespace MlDsaCore

/-- FIPS 204 Algorithms 6 to 8 (with `d > 0`; `d = 13`), one signing iteration that passes its checks: with `t = A s₁ + s₂`,
`(t₁, t₀) = Power2Round(t)`, `w = A y`, `z = y + c s₁` and the signer's hint
`h = MakeHint(-c t₀, w - c s₂ + c t₀)`, the verifier's value `w' = A z - c t₁ 2^d` satisfies
`UseHint(h, w') = HighBits(w)`, the signer's commitment, for every row `j` and every coefficient. -/
theorem recover_commitment (q γ2 m β d : ℕ) (hg : 0 < γ2) (hm : 0 < m) (hd : 0 < d)
    (hq : q = 2 * γ2 * m + 1)
    {Rq : Type*} [CommRing Rq] [Algebra (ZMod q) Rq] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι (ZMod q) Rq) {k l : ℕ}
    (A : Matrix (Fin k) (Fin l) Rq) (s₁ : Fin l → Rq) (s₂ : Fin k → Rq) (y : Fin l → Rq)
    (c : Rq)
    (hcs₂ : ∀ j, normInf q b (c * s₂ j) ≤ β)
    (hlow : ∀ j i, |MlDsaRound.lowBits q γ2 (coeff q b ((A.mulVec y) j - c * s₂ j) i)| <
      (γ2 : ℤ) - β)
    (hct₀ : ∀ j, normInf q b (c * p2rLow q d b ((A.mulVec s₁ + s₂) j)) < γ2)
    (j : Fin k) :
    useHintOf q γ2 b
        (hintOf q γ2 b (-(c * p2rLow q d b ((A.mulVec s₁ + s₂) j)))
          ((A.mulVec y) j - c * s₂ j + c * p2rLow q d b ((A.mulVec s₁ + s₂) j)))
        ((A.mulVec (y + c • s₁) - c • (fun j => (2 : Rq) ^ d * p2rHigh q d b ((A.mulVec s₁ + s₂) j))) j)
      = highPart q γ2 b ((A.mulVec y) j) := by sorry

end MlDsaCore
