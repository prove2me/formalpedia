-- Prove2me | Theorems.hex_73.hex_db.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_pair_mem
-- name    : Formalism.L2.SG.Pf.NcVal.OmVSt.OmX.pair_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:45:23.7153+00:00
-- url     : https://prove2.me/theorems/73dba4f1-6a5d-51cc-91cb-6e7f34a4a4f1
-- title:
--   Om X: pair mem
-- statement:
--   The Om X construction uses the pair mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/BaseLatticeLeSecondIsotropic.lean#L104-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/BaseLatticeLeSecondIsotropic.lean#L104-L122

import Mathlib
import Definitions.hex_08.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVZPrimHolds
import Definitions.hex_a0.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_BaseLatticeLeSecondIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word)

theorem Formalism.L2.SG.Pf.NcVal.OmVSt.OmX.pair_mem (v : PlX X) (s : Fv X.B.I.F v) (w : (VS D).V) (l : Fin X.B.I.n → X.B.I.E) (hl : l ∈ X.B.I.L)
    (hP : (VS D).L0 ≤ Pm X v s w) :
    hR (Fv X.B.I.F v) X.B.I.cm.sig X.B.I.J (ratV (F := X.B.I.F) (Fv X.B.I.F v) l)
      (sc (E := X.B.I.E) v s • ratV (F := X.B.I.F) (Fv X.B.I.F v) (crdOf X.B.I X.ιE X.bas w)) ∈ OEv (E := X.B.I.E) v := by sorry
