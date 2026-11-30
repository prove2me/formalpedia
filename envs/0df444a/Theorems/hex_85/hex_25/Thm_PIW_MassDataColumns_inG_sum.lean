-- Prove2me | Theorems.hex_85.hex_25.Thm_PIW_MassDataColumns_inG_sum
-- name    : PIW.MassDataColumns.inG_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:45:12.513916+00:00
-- url     : https://prove2.me/theorems/85253acf-9c76-5f25-b77c-baffb5a38416
-- title:
--   Mass Data Columns: in G sum
-- statement:
--   The Mass Data Columns construction uses the in G sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/InGMulInt.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/InGMulInt.lean#L36-L43

import Definitions.hex_e9.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_FirstProjMkVecEqMulVec
import Definitions.hex_f9.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_InGMulInt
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

theorem PIW.MassDataColumns.inG_sum {X : HidaSetting D} {p : TypX X} {ι : Type} (s : Finset ι) (f : ι → FpX X p)
    (h : ∀ i ∈ s, InG X p (f i)) : InG X p (∑ i ∈ s, f i) := by sorry
