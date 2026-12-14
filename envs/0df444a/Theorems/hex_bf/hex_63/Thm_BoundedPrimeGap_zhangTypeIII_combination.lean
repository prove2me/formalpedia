-- Prove2me | Theorems.hex_bf.hex_63.Thm_BoundedPrimeGap_zhangTypeIII_combination
-- name    : BoundedPrimeGap.zhangTypeIII_combination
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T15:53:53.420271+00:00
-- url     : https://prove2.me/theorems/bf63f002-d560-5e80-b160-0dbcd2b33053
-- title:
--   Zhang §6 and §13–§14: finite-list Type III deviation
-- statement:
--   Zhang (2014), §6 (6.2) with §13–§14: sum the core Type III estimate
--   over d|P(x), d<D2 and c in C_i(d), and convert x^{1-eps/2}/d into
--   x (log x)^{-A} for a finite list of Type III convolutions, giving
--   sum_i sum_d sum_c |Delta| <= x/(3 (log x)^A).  Takes the §13.1 core bound as
--   an explicit parameter; finite-list summation and admissibility algebra Open.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_db.hex_7b.Def_ZhangTheorem2Interface

import Definitions.hex_4e.hex_19.Def_ZhangTypeIIIInterface
open Filter
open Topology

namespace BoundedPrimeGap

theorem zhangTypeIII_combination
    {h : Fin 3500000 → ℕ} (hh : IsAdmissible h) (A : ℝ)
    (hcore : TypeIII_CoreBound ((1 : ℝ) / 1000)) :
    ∀ᶠ x : ℕ in atTop,
      ∀ γs : List (ℕ → ℝ),
        (∀ γ ∈ γs, IsTypeIII_Scale x γ) →
        (γs.map (fun γ => zhangDeltaSum x h γ)).sum ≤
          (x : ℝ) / 3 / (Real.log x) ^ A := by
  sorry

end BoundedPrimeGap
