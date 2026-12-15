-- Prove2me | Theorems.hex_ad.hex_8e.Thm_AnyWE_CEFCorrectness_theorem_5_6_k2
-- name    : AnyWE.CEFCorrectness.theorem_5_6_k2
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-15T19:08:30.154472+00:00
-- url     : https://prove2.me/theorems/ad8e84c7-13a1-51cd-b54f-21460897cde8
-- title:
--   Theorem 5.6: premise bound k = 2 branch
-- statement:
--   Theorem 5.6 for the fixed premise bound $k=2$: there is a fixed polynomial
--   $p$ transforming a PEF proof of indistinguishability and an EF proof of the
--   endpoint assertion for `Gen^(1)` into a PEF proof of correctness for
--   `Gen^(0)` with the stated length, space, and reciprocal-error bounds.
-- source:
--   Theorem 5.6, p. 41, from *SNARGs from any Witness Encryption, and More*; case split of the premise bound k into k=2 and k>=3.

import Mathlib
import Definitions.hex_92.hex_68.Def_AnyWE_CEFCorrectness_Sampler

namespace AnyWE.CEFCorrectness

theorem theorem_5_6_k2 (hk : 2 ≤ 2) : ∃ p : Polynomial ℕ,
    ∀ (m t s ℓ q : ℕ), 1 ≤ m → 1 ≤ t → 1 ≤ s → 1 ≤ ℓ → 1 ≤ q →
      ∀ ϵ : ℝ, 0 < ϵ → ϵ < 1 →
      ∀ (n a o : ℕ) (Gen₀ Gen₁ : SamplerAt n a o),
        PEFIndistAt 2 m t s ℓ ϵ Gen₀ Gen₁ →
      ∀ (F : Circuit n o) (efp : List (Finset Formula)),
        IsEFProof 2 (Gen₁.corrAssertion F .proper) efp → derivLength efp ≤ q →
        (0 : ℝ) < 1 / ϵ - ((p.eval (t + n) : ℕ) : ℝ) * ((max s (2 ^ ℓ) : ℕ) : ℝ) →
        ∃ cs : List (Finset Formula),
          IsPEFProof 2 (p.eval (t + q + n + F.size) * (max s (2 ^ ℓ)) ^ 2)
            (p.eval (t + q + n + F.size) * max s (2 ^ ℓ)) ℓ
            (1 / (1 / ϵ - ((p.eval (t + n) : ℕ) : ℝ) * ((max s (2 ^ ℓ) : ℕ) : ℝ)))
            (Gen₀.corrAssertion F .random) cs := by
  sorry

end AnyWE.CEFCorrectness
