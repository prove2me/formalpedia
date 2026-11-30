-- Prove2me | Theorems.hex_6e.hex_9e.Thm_PIW_MassDataColumns_mem_conjugate_level_finite_iff
-- name    : PIW.MassDataColumns.mem_conjugate_level_finite_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:06:53.556334+00:00
-- url     : https://prove2.me/theorems/6e9e1eaa-ac6c-5df0-a715-5f79b7e5341c
-- title:
--   Mass Data Columns: mem conjugate level finite iff
-- statement:
--   The Mass Data Columns construction uses the mem conjugate level finite iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/Transfer.lean#L128-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/Transfer.lean#L128-L146

import Definitions.hex_7d.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ClassCount
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_e8.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_f4.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Transfer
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
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.PoincareInHH PI.MassDataKppVolLemmas
open scoped TensorProduct
open Matrix

theorem PIW.MassDataColumns.mem_conjugate_level_finite_iff {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (x : X.B.I.Gf) :
    tf X.B.I hb x ∈ K2u X hb u ↔ (X.xu u)⁻¹ * x * X.xu u ∈ X.K2 := by sorry
