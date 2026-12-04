-- Prove2me | Theorems.hex_5b.hex_8d.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_hR_comb
-- name    : Formalism.L2.SG.Pf.NcVal.OmVSt.OmW.hR_comb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:49:27.536201+00:00
-- url     : https://prove2.me/theorems/5b8d1a4f-17d3-5e14-bb59-635ed5860fbe
-- title:
--   Om W: h R comb
-- statement:
--   The Om W construction uses the h R comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/NegNatUnit.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/NegNatUnit.lean#L36-L45

import Mathlib
import Definitions.hex_83.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_HRSmulERight
import Definitions.hex_e4.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_NegNatUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word)

theorem Formalism.L2.SG.Pf.NcVal.OmVSt.OmW.hR_comb (v : PlX X) (c : Fin (D.R.rS + 1 + D.R.rS) → Fv X.B.I.F v ⊗[X.B.I.F] X.B.I.E)
    (j : Fin (D.R.rS + 1 + D.R.rS)) :
    hR (Fv X.B.I.F v) X.B.I.cm.sig X.B.I.J (yTup X u' v j) (∑ i, c i • yTup X u' v i) =
      c (piv D.R.rS j) * inclR (Fv X.B.I.F v) (cD X u' j) := by sorry
