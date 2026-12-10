-- Prove2me | Theorems.hex_b8.hex_b4.Thm_KloostermanWignerMagic_character_parseval_sum
-- name    : KloostermanWignerMagic.character_parseval_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:40:15.703283+00:00
-- url     : https://prove2.me/theorems/b8b4bc93-6828-5668-855a-ffbdc8ad19f4
-- title:
--   Character parseval sum: Exact cleared-denominator Parseval identity for non-principal multiplicative
-- statement:
--   Exact cleared-denominator Parseval identity for non-principal multiplicative
--       character states |psi_chi> on F_p:
--       p^2*(p - 1)*(1/p) - (p - 1) - 2 = p^2 - 2*p - 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KloostermanWignerMagic.character_parseval_sum` from `lean/KloostermanWignerMagic.lean` (`ARR-2026-0EPZG2197D827BB3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kloosterman Magic States, Exact Discrete Wigner Negativity Bounds, and Affine Blocking-Set Obstructions in Odd Prime Dimensions", AIRR.SCIENCE record ARR-2026-0EPZG2197D827BB3, https://airr.science/papers/ARR-2026-0EPZG2197D827BB3/ — lean/KloostermanWignerMagic.lean#L42-L47

theorem KloostermanWignerMagic.character_parseval_sum (p : Int) :
    p * (p - 1) - (p - 1) - 2 = p * p - 2 * p - 1 := by sorry
