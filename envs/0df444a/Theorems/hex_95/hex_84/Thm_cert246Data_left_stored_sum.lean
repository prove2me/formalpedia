-- Prove2me | Theorems.hex_95.hex_84.Thm_cert246Data_left_stored_sum
-- name    : cert246Data.left_stored_sum
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:59:06.89497+00:00
-- url     : https://prove2.me/theorems/95847787-5e3b-5d59-89b9-7e1f70e10dfd
-- title:
--   The 138 stored norm rows equal the full 1,295 by 1,295 integer quadratic form
-- statement:
--   For Axiom Math’s dimension 50 polynomial, the sum of the 138 stored signed norm rows equals the full ordered double sum of the integer norm pairing over the 1,295 basis labels. This discharges the left row-sum hypothesis of the explicit certificate reduction.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Sparse/{SignedSound,AccessorBridge,LhsSound}.lean, LHS/HighLevel.lean, LHS/ConcreteSound/, LHS/Assembly/ and Witness.lean, adapted for the hosted verifier.

import Definitions.hex_62.hex_a3.Def_PG246_QuadraticForms
import Definitions.hex_c9.hex_d9.Def_PG246_StoredTotals
open PrimeGaps PrimeGaps.Gap246

theorem cert246Data.left_stored_sum :
    (∑ row : Fin 138, certLhsStoredRow row) =
      ∑ i, ∑ j, preEpsWitnessInt.lhsPairTerm i j := by sorry
