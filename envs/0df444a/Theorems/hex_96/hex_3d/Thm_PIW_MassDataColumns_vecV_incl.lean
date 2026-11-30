-- Prove2me | Theorems.hex_96.hex_3d.Thm_PIW_MassDataColumns_vecV_incl
-- name    : PIW.MassDataColumns.vecV_incl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:26:12.804029+00:00
-- url     : https://prove2.me/theorems/963de8bb-fadc-5bc5-9ee6-610f9f32f7c0
-- title:
--   Mass Data Columns: vec V incl
-- statement:
--   The Mass Data Columns construction uses the vec V incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/MemK2HpIffBeta.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/MemK2HpIffBeta.lean#L100-L103

import Definitions.hex_20.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_MemK2HpIffCong
import Definitions.hex_fa.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_MemK2HpIffBeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {D : D7}

theorem PIW.MassDataColumns.vecV_incl (X : HidaSetting D) (p : TypX X) (y : Fin X.B.I.n → X.B.I.E) :
    PI.FinKW.vecV X.B.I p.1 (Formalism.L2.SG.HidaSetting.incl X.B.I y) = ratV (F := X.B.I.F) (Fv X.B.I.F p.1) y := by sorry
