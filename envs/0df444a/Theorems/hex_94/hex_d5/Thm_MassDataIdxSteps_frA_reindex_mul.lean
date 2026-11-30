-- Prove2me | Theorems.hex_94.hex_d5.Thm_MassDataIdxSteps_frA_reindex_mul
-- name    : MassDataIdxSteps.frA_reindex_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:40:17.208334+00:00
-- url     : https://prove2.me/theorems/94d5d328-bb9c-55ea-a5be-fcd2e406f333
-- title:
--   Mass Data Idx Steps: fr A reindex mul
-- statement:
--   The Mass Data Idx Steps construction uses the fr A reindex mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsMulVec.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsMulVec.lean#L11-L14

import Definitions.hex_20.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstCoordsMulVec
import Definitions.hex_3c.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
open scoped TensorProduct

theorem MassDataIdxSteps.frA_reindex_mul {R m n : Type} [CommRing R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (A B : Matrix m m R) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by sorry
