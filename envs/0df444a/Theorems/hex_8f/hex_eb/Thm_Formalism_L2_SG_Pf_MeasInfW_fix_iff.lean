-- Prove2me | Theorems.hex_8f.hex_eb.Thm_Formalism_L2_SG_Pf_MeasInfW_fix_iff
-- name    : Formalism.L2.SG.Pf.MeasInfW.fix_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:01:18.97914+00:00
-- url     : https://prove2.me/theorems/8feb7103-4ed3-5b25-aea6-5cacd2248ff4
-- title:
--   Meas Inf W: fix iff
-- statement:
--   The Meas Inf W construction uses the fix iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/NilpotentMeasureRecursion.lean#L62-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/NilpotentMeasureRecursion.lean#L62-L90

import Mathlib
import Definitions.hex_95.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ConjSubMulVec
import Definitions.hex_b9.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_NilpotentMeasureRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.SG.AdBridge Formalism.L2.SG.HidaSetting
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso I)

theorem Formalism.L2.SG.Pf.MeasInfW.fix_iff (g : HI I) (x : Fin I.n → I.E) :
    Formalism.L2.SG.Sub.lin (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf I.F) I.cm.sig I.J g
              (Formalism.L2.SG.Sub.ratV (F := I.F) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf I.F) x) =
              Formalism.L2.SG.Sub.ratV (F := I.F) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf I.F) x ↔
      ∀ v, ((I.P v)⁻¹ * Mv I g v * I.P v) *ᵥ rv I v x = rv I v x := by sorry
