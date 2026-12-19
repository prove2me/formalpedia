-- Prove2me | Theorems.hex_8c.hex_d0.Thm_cert246Data_right_stored_sum
-- name    : cert246Data.right_stored_sum
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:26:20.544418+00:00
-- url     : https://prove2.me/theorems/8cd00bbe-eb71-5bec-aa76-2e6d454a4265
-- title:
--   The 172 stored marginal rows equal the full 1,295 by 1,295 integer quadratic form
-- statement:
--   The sum of the 172 signed stored marginal rows for the dimension 50 polynomial equals the complete ordered double sum of its integer marginal pair terms.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/RHS/, Sparse/ and Witness.lean. Combined with direct weight balance and explicit blocks.

import Definitions.hex_62.hex_a3.Def_PG246_QuadraticForms
import Definitions.hex_c9.hex_d9.Def_PG246_StoredTotals
open PrimeGaps PrimeGaps.Gap246

theorem cert246Data.right_stored_sum :
    (∑ row : Fin 172, certRhsStoredRow row) =
      ∑ i, ∑ j, preEpsWitnessInt.rhsPairTerm i j := by sorry
