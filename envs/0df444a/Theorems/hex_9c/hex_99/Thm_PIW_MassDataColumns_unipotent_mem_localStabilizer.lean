-- Prove2me | Theorems.hex_9c.hex_99.Thm_PIW_MassDataColumns_unipotent_mem_localStabilizer
-- name    : PIW.MassDataColumns.unipotent_mem_localStabilizer
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:17:40.826133+00:00
-- url     : https://prove2.me/theorems/9c99db26-be6f-584c-a7ff-954c968d4239
-- title:
--   Mass Data Columns: unipotent mem local Stabilizer
-- statement:
--   The Mass Data Columns construction uses the unipotent mem local Stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/MemK2HpIffCong.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/MemK2HpIffCong.lean#L74-L79

import Definitions.hex_1b.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_PrincipalCongruenceLeLevel
import Definitions.hex_f4.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Transfer
import Definitions.hex_9e.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImASubKpp
import Definitions.hex_20.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_MemK2HpIffCong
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

theorem PIW.MassDataColumns.unipotent_mem_localStabilizer (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X) :
    xuP X hb u p ∈ Kv X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) p.1 := by sorry
