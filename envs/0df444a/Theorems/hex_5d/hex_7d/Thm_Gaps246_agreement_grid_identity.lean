-- Prove2me | Theorems.hex_5d.hex_7d.Thm_Gaps246_agreement_grid_identity
-- name    : Gaps246.agreement_grid_identity
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:59:58.7535+00:00
-- url     : https://prove2.me/theorems/5d7df8b3-338d-5c91-bd88-173ea9c968a5
-- title:
--   Coordinate agreement as a restricted grid sum
-- statement:
--   The agreement kernel on squarefree tuples gives precisely the grid sum restricted to pairs in the sieve domain. Only the distinguished coordinate can vary between the two profiles.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Gap246/Sieve/Weight and Sieve/S2m, with a direct prime-by-prime expansion. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_44.hex_f3.Def_PG246_PrimeKernel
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

theorem Gaps246.agreement_grid_identity (k N : ℕ) (δ θ ε : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) :
    let I := fun (m : Fin k) (p : ℝ) (x y : Option (Fin k)) =>
      if stripM m x = stripM m y then
        if stripM m x = none then 1 / (localPhi p x * localPhi p y) else 1 / (p-1)
      else 0
    let A := gridAxis N δ θ ε
    let G := Fintype.piFinset (fun _ : Fin k => A)
    let D := PG246Weights.domain k N δ θ ε
    profileForm k N δ θ ε F I =
      ∑ m : Fin k, ∑ r ∈ G with (∏ i ∈ univ.erase m, (r i : ℝ)) ≤ radius N δ θ ^ (1-ε), ∑ a ∈ A,
        if r ∈ D ∧ Function.update r m a ∈ D then
          profileVal N δ θ F r * profileVal N δ θ F (Function.update r m a) /
            ((a.totient:ℝ) * ∏ i, ((r i).totient:ℝ))
        else 0 := by sorry
