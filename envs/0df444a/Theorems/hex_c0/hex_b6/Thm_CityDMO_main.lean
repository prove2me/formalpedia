-- Prove2me | Theorems.hex_c0.hex_b6.Thm_CityDMO_main
-- name    : CityDMO.main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T12:16:40.739733+00:00
-- url     : https://prove2.me/theorems/c0b6baab-4961-5ac2-92a8-81df91309768
-- title:
--   Single-server PIR implies oblivious transfer
-- statement:
--   Let $P$ be a perfectly correct PIR for $n$-bit databases with $\ell$-bit answers, where $\ell<n$, and let $k$ be the number of runs. Then the DMO construction is a bit 1-out-of-2 oblivious transfer with:
--
--   1. **perfect correctness:** the receiver always outputs $b_\sigma$;
--   2. **statistical sender privacy:** every function $A$ of the receiver's view has $\mathrm{advS}(\sigma,b,A)\le e^{-k/(n-1)}$;
--   3. **receiver privacy:** every distinguisher $D$ of receiver messages has $\mathrm{advR}(D)\le\sum_{t<k}\mathrm{advPIR}(\mathrm{red}(D,t))$.
-- source:
--   G. Di Crescenzo, T. Malkin, R. Ostrovsky, Single Database Private Information Retrieval Implies Oblivious Transfer, EUROCRYPT 2000, LNCS 1807, https://doi.org/10.1007/3-540-45539-6_10 (main theorem: non-trivial single-server PIR implies honest-but-curious 1-out-of-2 OT, via parallel runs and XOR). The explicit bound delta(n,l) and the fixed hybrid reduction are this formalization's quantitative form.

import Definitions.hex_7c.hex_d6.Def_CityDMO

namespace CityDMO

/-- **DMO00: single-server PIR implies oblivious transfer.** From any perfectly correct
one-round PIR whose answers are shorter than the database (`ℓ < n`), the `k`-run DMO
construction is a bit 1-out-of-2 OT that is perfectly correct, statistically sender-private
against honest-but-curious receivers with advantage at most `exp(-k/(n-1))`, and
receiver-private with advantage at most the sum of the PIR privacy advantages of the fixed
reductions `red P D t`. -/
theorem main {n ℓ : ℕ} (P : PIR n ℓ) (hP : P.Correct) (hℓ : ℓ < n) (k : ℕ) :
    (∀ (σ b₀ b₁ : Bool) (w : Fin k → RCoin P) (v : Fin k → SCoin P),
        output P σ b₀ b₁ w v = if σ then b₁ else b₀) ∧
    (∀ (σ b : Bool) (A : RView P k → Bool),
        advS P σ b A ≤ Real.exp (-((k : ℝ) / ((n - 1 : ℕ) : ℝ)))) ∧
    (∀ D : Dist (Fin k → P.Q × (Fin n × Fin n)),
        advR P D ≤ ∑ t : Fin k, advPIR P (red P D t)) := by sorry

end CityDMO
