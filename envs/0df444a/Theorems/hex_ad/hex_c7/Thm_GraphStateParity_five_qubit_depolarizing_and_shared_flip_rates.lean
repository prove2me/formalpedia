-- Prove2me | Theorems.hex_ad.hex_c7.Thm_GraphStateParity_five_qubit_depolarizing_and_shared_flip_rates
-- name    : GraphStateParity.five_qubit_depolarizing_and_shared_flip_rates
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T22:45:39.118837+00:00
-- url     : https://prove2.me/theorems/adc7938a-1dc6-5b2b-83a1-6079231b1f6a
-- title:
--   Five-qubit parity flips under independent and shared Pauli errors
-- statement:
--   Consider the five-site stabilizer $XZZZZ$. The labels $0,1,2,3$ denote $I,X,Y,Z$. At each site the identity has probability $17/20$ and each nonidentity Pauli has probability $1/20$, for total error probability $3/20$. A Pauli word flips the parity exactly when it anticommutes with the stabilizer on an odd number of sites. Compare independent draws at the five sites with one shared Pauli draw applied at all five sites. The theorem verifies normalization and the single-site marginal weights, and computes the parity-flip probabilities exactly as $2101/6250$ for independent draws and $1/10$ for the shared draw.
-- source:
--   Hayata Yamasaki and Sathyawageeswar Subramanian, Constant-time one-shot testing of large-scale graph states, Eq. (18) and Table 1, https://arxiv.org/html/2201.11127#S0.E18. The shared-Pauli model is an additional comparison constructed here.

import Mathlib

open scoped BigOperators

theorem GraphStateParity.five_qubit_depolarizing_and_shared_flip_rates :
    let weight : Fin 4 → ℕ := fun pauli => if pauli = 0 then 17 else 1
    let stabilizer : Fin 5 → Fin 4 := fun site => if site = 0 then 1 else 3
    let flips : (Fin 5 → Fin 4) → Bool := fun error =>
      ((Finset.univ.filter fun site =>
        error site ≠ 0 ∧ error site ≠ stabilizer site).card % 2 == 1)
    let jointWeight : (Fin 5 → Fin 4) → ℕ := fun error => ∏ site, weight (error site)
    let independentFlipWeight := ∑ error, if flips error then jointWeight error else 0
    let sharedFlipWeight := ∑ pauli, if flips (fun _ => pauli) then weight pauli else 0
    (∑ pauli, weight pauli) = 20 ∧
    (∑ error, jointWeight error) = 20 ^ 5 ∧
    (∀ (site : Fin 5) (pauli : Fin 4),
      (∑ error : Fin 5 → Fin 4, if error site = pauli then jointWeight error else 0) =
        weight pauli * 20 ^ 4) ∧
    (independentFlipWeight : ℚ) / 20 ^ 5 = 2101 / 6250 ∧
    (sharedFlipWeight : ℚ) / 20 = 1 / 10 := by sorry
