-- Prove2me | Theorems.hex_59.hex_a5.Thm_PIW_MassDataColumns_g_mem_p
-- name    : PIW.MassDataColumns.g_mem_p
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:27:49.071512+00:00
-- url     : https://prove2.me/theorems/59a55fa2-13aa-508d-9412-95e5c2e19bcf
-- title:
--   Mass Data Columns: g mem p
-- statement:
--   The Mass Data Columns construction uses the g mem p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/MemK2HpIffBeta.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/MemK2HpIffBeta.lean#L18-L25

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

theorem PIW.MassDataColumns.g_mem_p (X : HidaSetting D) (p : TypX X) : ((X.B.g : ℕ) : 𝓞 X.B.I.F) ∈ p.1.asIdeal := by sorry
