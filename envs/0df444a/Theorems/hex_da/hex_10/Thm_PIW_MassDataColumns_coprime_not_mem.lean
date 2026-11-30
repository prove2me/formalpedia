-- Prove2me | Theorems.hex_da.hex_10.Thm_PIW_MassDataColumns_coprime_not_mem
-- name    : PIW.MassDataColumns.coprime_not_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:28:33.04014+00:00
-- url     : https://prove2.me/theorems/da10999e-ef29-51c3-ab91-aff4eecb08c3
-- title:
--   Mass Data Columns: coprime not mem
-- statement:
--   The Mass Data Columns construction uses the coprime not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/MemK2HpIffBeta.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/MemK2HpIffBeta.lean#L27-L35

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

theorem PIW.MassDataColumns.coprime_not_mem (X : HidaSetting D) (p : TypX X) (c : ℕ) (hc : Nat.Coprime c X.B.g) :
    ((c : ℕ) : 𝓞 X.B.I.F) ∉ p.1.asIdeal := by sorry
