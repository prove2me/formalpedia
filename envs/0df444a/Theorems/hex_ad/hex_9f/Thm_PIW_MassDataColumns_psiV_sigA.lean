-- Prove2me | Theorems.hex_ad.hex_9f.Thm_PIW_MassDataColumns_psiV_sigA
-- name    : PIW.MassDataColumns.psiV_sigA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:10:40.587774+00:00
-- url     : https://prove2.me/theorems/ad9f47b0-941a-4558-bb01-2af53f8f15b7
-- title:
--   Mass Data Columns: psi V sig A
-- statement:
--   The Mass Data Columns construction uses the psi V sig A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/ThetaEpsCases.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/ThetaEpsCases.lean#L14-L23

import Definitions.hex_4b.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HModelAllOf
import Definitions.hex_b4.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImABwdEps
import Definitions.hex_8d.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ThetaEpsCases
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

theorem PIW.MassDataColumns.psiV_sigA (X : HidaSetting D) (p : TypX X) (t : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) :
    PI.FinKW.psiV X.B.I p.1 (sigA X.B.I t) =
      sigR (Fv X.B.I.F p.1) X.B.I.cm.sig (PI.FinKW.psiV X.B.I p.1 t) := by sorry
