-- Prove2me | Theorems.hex_63.hex_50.Thm_GlobalTheory_Desc_HermComb_common_den
-- name    : GlobalTheory.Desc.HermComb.common_den
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:12:53.102639+00:00
-- url     : https://prove2.me/theorems/63504c77-4eea-58ed-94ca-ad84437cfe09
-- title:
--   Herm Comb: common den
-- statement:
--   The Herm Comb construction uses the common den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenMultipleHermitianPositiveCombination.lean#L36-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenMultipleHermitianPositiveCombination.lean#L36-L48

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

theorem GlobalTheory.Desc.HermComb.common_den (n r : ℕ) (c₀ : ℚ) (c : Fin r → ℚ) (M : Fin r → Matrix (Fin n) (Fin n) ℚ) :
    ∃ D : ℕ, 1 ≤ D ∧ (∃ m : ℤ, (D : ℚ) * c₀ = m) ∧ (∀ i, ∃ m : ℤ, (D : ℚ) * c i = m) ∧
      ∀ i k l, ∃ m : ℤ, (D : ℚ) * M i k l = m := by sorry
