-- Prove2me | Theorems.hex_bc.hex_51.Thm_GlobalTheory_Desc_HermComb_int_of_den_dvd
-- name    : GlobalTheory.Desc.HermComb.int_of_den_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:10:56.883137+00:00
-- url     : https://prove2.me/theorems/bc517637-eae0-53aa-bd8b-96aee418b48a
-- title:
--   Herm Comb: int of den dvd
-- statement:
--   The Herm Comb construction uses the int of den dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenMultipleHermitianPositiveCombination.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenMultipleHermitianPositiveCombination.lean#L30-L34

import Mathlib
import Definitions.hex_35.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitEqPositiveSquaresTimesSelfAdjointStatement
import Definitions.hex_27.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfAdjointEndoRelatingHermitianFormsStatement
import Definitions.hex_b1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianEndoMatrixRationalInLatticeBasisStatement
import Definitions.hex_7e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDefRealGramPairHermitianFormsStatement
import Definitions.hex_87.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatrixIdentityTransferToComplexMapStatement
import Definitions.hex_79.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormEqCombinationOfSelfAdjointIdentityStatement
import Definitions.hex_49.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NsmulAevalMemLatticeOfIntRationalMatrixStatement
import Definitions.hex_c4.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenMultipleHermitianPositiveCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.HermComb

theorem GlobalTheory.Desc.HermComb.int_of_den_dvd (q : ℚ) (D : ℕ) (h : q.den ∣ D) : ∃ m : ℤ, (D : ℚ) * q = m := by sorry
