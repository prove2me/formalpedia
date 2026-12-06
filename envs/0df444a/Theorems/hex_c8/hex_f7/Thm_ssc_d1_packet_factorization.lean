-- Prove2me | Theorems.hex_c8.hex_f7.Thm_ssc_d1_packet_factorization
-- name    : ssc_d1_packet_factorization
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:25.244187+00:00
-- url     : https://prove2.me/theorems/c8f79545-6f98-5b63-a266-15a4ff8368eb
-- title:
--   Coefficient extraction across disjoint packet variables
-- statement:
--   If each packet has its own mode variables, a coefficient of the product is the product of the packet coefficients at the restrictions of that exponent vector, including exponents outside the supports.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.6, coefficient extraction over packets. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.BigOperators

theorem ssc_d1_packet_factorization {R κ : Type} [CommSemiring R] [Fintype κ] {σ : κ → Type}
    (Q : ∀ t, MvPolynomial (σ t) R) (β : (Σ t, σ t) →₀ ℕ) :
    (Finset.univ.prod (fun t => MvPolynomial.rename (Sigma.mk t) (Q t))).coeff β =
      Finset.univ.prod (fun t => (Q t).coeff (β.split t)) := by sorry
