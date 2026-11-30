-- Prove2me | Theorems.hex_81.hex_4f.Thm_MassDataIdxSteps_reindex_one_mem
-- name    : MassDataIdxSteps.reindex_one_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:53:13.389151+00:00
-- url     : https://prove2.me/theorems/814fd306-d2d1-57a7-8800-f1e9245194f1
-- title:
--   Mass Data Idx Steps: reindex one mem
-- statement:
--   The Mass Data Idx Steps construction uses the reindex one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ParabolicImageOfFrameBasis.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ParabolicImageOfFrameBasis.lean#L11-L25

import Definitions.hex_64.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicImageOfBasisAdapted
import Definitions.hex_67.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfSplitLat
import Definitions.hex_a9.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicImageOfFrameBasis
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
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed Matrix

theorem MassDataIdxSteps.reindex_one_mem {R ι n : Type} [CommRing R] [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    (e : n ≃ ι) (I : Ideal R) (M : Matrix n n R) :
    (∀ i j, (Matrix.reindex e e M - 1) i j ∈ I) ↔ ∀ i j, (M - 1) i j ∈ I := by sorry
