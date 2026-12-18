-- Prove2me | Theorems.hex_98.hex_db.Thm_MlDsaCore_signature_verifies
-- name    : MlDsaCore.signature_verifies
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:24:14.888186+00:00
-- url     : https://prove2.me/theorems/98db17bb-cd5f-5a9f-9181-ab840a8e8808
-- title:
--   An honest ML-DSA signature is accepted by Verify_internal (hash, encodings and sampler abstract)
-- statement:
--   **An honest signature is accepted.** With the data and hypotheses of the previous statement, let $\mu$ be the message representative (the same for signer and verifier), $H$ a hash, $\mathrm{enc}$ the encoding of the commitment and $\mathrm{SampleInBall}$ the challenge sampler, all abstract. Suppose the signer sets $\tilde c=H(\mu,\mathrm{enc}(\mathrm{HighBits}(\mathbf w)))$, $c=\mathrm{SampleInBall}(\tilde c)$ and $\mathbf z=\mathbf y+c\mathbf s_1$, with $\|\mathbf z\|_\infty<\gamma_1-\beta$ (the check of Algorithm 7, line 23). Then ML-DSA.Verify_internal accepts the signature $(\tilde c,\mathbf z,\mathbf h)$: its two tests, $\|\mathbf z\|_\infty<\gamma_1-\beta$ and $\tilde c=H(\mu,\mathrm{enc}(\mathbf w_1'))$, both hold, because $\mathbf w_1'=\mathrm{HighBits}(\mathbf w)$ by the previous statement. Limits: assumes the signer's $tr$ equals $H(pk)$ so that both sides use the same $\mu$ (key generation, Algorithm 6, line 9), assumes encodings round-trip (for the hint this needs at most $\omega$ ones, the signer's check of Algorithm 7, line 28, which the proof does not use), and models the hash, encodings and sampler abstractly; nothing about unforgeability or about the rejection loop terminating.
-- source:
--   NIST FIPS 204 (Aug 13 2024), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf, Algorithms 6, 7 and 8 (Sections 6.1 to 6.3), Section 7.4 (Algorithms 35 to 40); RFC 9964 Section 4 (JOSE use of Algorithm 2)

import Mathlib
import Definitions.hex_f3.hex_70.Def_MlDsaCore

namespace MlDsaCore

/-- One honest signing iteration that passes its checks produces a signature that
`ML-DSA.Verify_internal` accepts (FIPS 204 Algorithms 6 to 8; hash, encodings and the challenge sampler
are abstract; `t = A s₁ + s₂`, `(t₁, t₀) = Power2Round(t)`, `w = A y`, `z = y + c s₁`,
`h = MakeHint(-c t₀, w - c s₂ + c t₀)`, `c̃ = H(μ, w₁Encode(HighBits(w)))`, `c = SampleInBall(c̃)`). -/
theorem signature_verifies (q γ2 m β d γ1 : ℕ) (hg : 0 < γ2) (hm : 0 < m) (hd : 0 < d)
    (hq : q = 2 * γ2 * m + 1)
    {Rq : Type*} [CommRing Rq] [Algebra (ZMod q) Rq] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι (ZMod q) Rq) {k l : ℕ}
    (A : Matrix (Fin k) (Fin l) Rq) (s₁ : Fin l → Rq) (s₂ : Fin k → Rq) (y : Fin l → Rq)
    {M C W : Type*} (μ : M) (H : M → W → C) (enc : (Fin k → ι → ℤ) → W) (sampleInBall : C → Rq)
    (ctilde : C) (c : Rq)
    (hc : c = sampleInBall ctilde)
    (hctilde : ctilde = H μ (enc (fun j => highPart q γ2 b ((A.mulVec y) j))))
    (hz : ∀ i, (normInf q b ((y + c • s₁) i) : ℤ) < (γ1 : ℤ) - β)
    (hcs₂ : ∀ j, normInf q b (c * s₂ j) ≤ β)
    (hlow : ∀ j i, |MlDsaRound.lowBits q γ2 (coeff q b ((A.mulVec y) j - c * s₂ j) i)| <
      (γ2 : ℤ) - β)
    (hct₀ : ∀ j, normInf q b (c * p2rLow q d b ((A.mulVec s₁ + s₂) j)) < γ2) :
    verifyAccepts q γ2 d γ1 β b A (fun j => p2rHigh q d b ((A.mulVec s₁ + s₂) j)) μ H enc sampleInBall
      ctilde (y + c • s₁)
      (fun j => hintOf q γ2 b (-(c * p2rLow q d b ((A.mulVec s₁ + s₂) j)))
        ((A.mulVec y) j - c * s₂ j + c * p2rLow q d b ((A.mulVec s₁ + s₂) j))) := by sorry

end MlDsaCore
