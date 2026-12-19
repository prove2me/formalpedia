-- Prove2me | Theorems.hex_95.hex_e0.Thm_Gaps246_prime_grid_cumulative
-- name    : Gaps246.prime_grid_cumulative
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:10:20.165703+00:00
-- url     : https://prove2.me/theorems/95e02d61-9f99-59fd-8f4b-a139060d5470
-- title:
--   Cumulative mass of the logarithmic prime grid
-- statement:
--   For every fixed $x\ge0$, the reciprocal totient mass of integers coprime to $W$ up to $R^x$, divided by $\varphi(W)\log R/W$, tends to $x$ when $R=N^{\theta/2-\delta}$ grows with positive exponent.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Gap246/Sieve/S2. Direct normalized pair and rectangular grid formulation. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_51.hex_d9.Def_PG246_PrimeGrid
import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights
open Filter
open scoped Topology PrimeGaps

theorem Gaps246.prime_grid_cumulative (δ θ x : ℝ) (hb : 0 < θ / 2 - δ) (hx : 0 ≤ x) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 ⌊radius N δ θ ^ x⌋₊ with n.Coprime (W N), 1 / (n.totient : ℝ)) /
        gridScale N δ θ) atTop (𝓝 x) := by sorry
