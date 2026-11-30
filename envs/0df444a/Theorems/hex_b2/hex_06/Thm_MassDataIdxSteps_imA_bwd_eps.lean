-- Prove2me | Theorems.hex_b2.hex_06.Thm_MassDataIdxSteps_imA_bwd_eps
-- name    : MassDataIdxSteps.imA_bwd_eps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:54:15.86413+00:00
-- url     : https://prove2.me/theorems/b2060e8a-e51f-52e4-8c59-e4233deaabf0
-- title:
--   Mass Data Idx Steps: im A bwd eps
-- statement:
--   The Mass Data Idx Steps construction uses the im A bwd eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImABwdEps.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImABwdEps.lean#L33-L37

import Definitions.hex_f0.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAInModPSplit
import Definitions.hex_b4.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImABwdEps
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D)

theorem MassDataIdxSteps.imA_bwd_eps (p : TypX X) (i : Fin D.R.k) :
    epsP X p • PI.FinKW.vecV X.B.I p.1 (X.bwd i) = 0 := by sorry
