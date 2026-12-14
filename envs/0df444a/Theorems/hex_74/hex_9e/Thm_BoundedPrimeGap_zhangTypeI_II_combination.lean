-- Prove2me | Theorems.hex_74.hex_9e.Thm_BoundedPrimeGap_zhangTypeI_II_combination
-- name    : BoundedPrimeGap.zhangTypeI_II_combination
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T15:38:41.385565+00:00
-- url     : https://prove2.me/theorems/749e40be-98f8-5a19-8fb1-0796fafdf8bb
-- title:
--   Zhang §11–§12: Type I/II deviation from Lemma 10 and Lemma 11
-- statement:
--   Zhang (2014), §11--§12: for gamma = alpha * beta of Type I
--   (x_1 < N <= x_2) or Type II (x_2 < N < 2 x^{1/2}), the dispersion
--   factorisation d = r q, the Vaughan/Cauchy reductions, Lemma 10 (large sieve)
--   and Lemma 11 (Weil) give sum_{d,c} |Delta(gamma;d,c)| << x L^{-A}.
--   States the uniform finite-list Type I/II deviation bound; the §11--§12
--   dispersion algebra is the genuine Open content.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_db.hex_7b.Def_ZhangTheorem2Interface

import Definitions.hex_0e.hex_80.Def_ZhangTypeI_II_Interface
open Filter
open Topology

namespace BoundedPrimeGap

theorem zhangTypeI_II_combination
    {h : Fin 3500000 → ℕ} (hh : IsAdmissible h)
    (A : ℝ) :
    ∀ᶠ x : ℕ in atTop,
      ∀ γs : List (ℕ → ℝ),
        (∀ γ ∈ γs, IsTypeI_II_Scale x γ) →
        (γs.map (fun γ => zhangDeltaSum x h γ)).sum ≤
          (x : ℝ) / 3 / (Real.log x) ^ A := by
  sorry

end BoundedPrimeGap
