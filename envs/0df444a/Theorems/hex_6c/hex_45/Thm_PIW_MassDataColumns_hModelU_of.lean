-- Prove2me | Theorems.hex_6c.hex_45.Thm_PIW_MassDataColumns_hModelU_of
-- name    : PIW.MassDataColumns.hModelU_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:37:37.491438+00:00
-- url     : https://prove2.me/theorems/6c450507-d0c4-5de8-991a-4e8c6ff870d4
-- title:
--   Mass Data Columns: h Model U of
-- statement:
--   The Mass Data Columns construction uses the h Model U of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/HModelAllOf.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/HModelAllOf.lean#L41-L51

import Definitions.hex_5d.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdapt
import Definitions.hex_fa.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_MemK2HpIffBeta
import Definitions.hex_24.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxAsm
import Definitions.hex_4b.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HModelAllOf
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
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}

theorem PIW.MassDataColumns.hModelU_of (hD : DClauseAll) (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (u : D.what₂.Word)
    (hT : X.MeasTie hb) (hL : X.LevelSubgroupNormalized) (p : TypX X) (hA : HAdaptQ X hb u p) : HModelU X hb u p := by sorry
