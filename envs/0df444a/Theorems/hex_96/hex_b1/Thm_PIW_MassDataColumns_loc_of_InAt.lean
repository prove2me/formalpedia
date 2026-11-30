-- Prove2me | Theorems.hex_96.hex_b1.Thm_PIW_MassDataColumns_loc_of_InAt
-- name    : PIW.MassDataColumns.loc_of_InAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:26:18.38985+00:00
-- url     : https://prove2.me/theorems/96b18c13-70ca-5222-ab0b-a68480c52634
-- title:
--   Mass Data Columns: loc of In At
-- statement:
--   The Mass Data Columns construction uses the loc of In At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/MemK2HpIffBeta.lean#L37-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/MemK2HpIffBeta.lean#L37-L60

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

theorem PIW.MassDataColumns.loc_of_InAt (X : HidaSetting D) (p : TypX X) (w : VA X.B.I) (h : InAt X.B.I X.B.g X.B.g w) :
    PI.FinKW.vecV X.B.I p.1 w ∈ gLam X p := by sorry
