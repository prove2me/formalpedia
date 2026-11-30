-- Prove2me | Theorems.hex_a7.hex_5b.Thm_MassDataIdxCore_secondSplit_tensor_vector
-- name    : MassDataIdxCore.secondSplit_tensor_vector
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T23:51:34.485159+00:00
-- url     : https://prove2.me/theorems/a75b3124-6776-40ed-b8e4-32db007aad43
-- title:
--   Mass Data Idx Core: second Split tensor vector
-- statement:
--   The Mass Data Idx Core construction uses the second Split tensor vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondSplitTensorVector.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondSplitTensorVector.lean#L50-L52

import Mathlib
import Definitions.hex_14.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedCore
import Definitions.hex_4f.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondSplitTensorVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxCore
open Matrix
variable {K T : Type} [Field K] [CommRing T] [Algebra K T] (O : ValuationSubring K) {n : Type} [Fintype n]
  [DecidableEq n]
variable (θ : T ≃ₐ[K] K × K) (J : Matrix n n T) (P : GL n K)

theorem MassDataIdxCore.secondSplit_tensor_vector (j : n) : (fun i => t2 θ (tv θ P j i)) = 0 := by sorry
