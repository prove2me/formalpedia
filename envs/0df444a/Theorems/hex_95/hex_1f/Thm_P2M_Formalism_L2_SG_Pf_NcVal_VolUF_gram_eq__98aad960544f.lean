-- Prove2me | Theorems.hex_95.hex_1f.Thm_P2M_Formalism_L2_SG_Pf_NcVal_VolUF_gram_eq__98aad960544f
-- name    : P2M_Formalism_L2_SG_Pf_NcVal_VolUF_gram_eq__98aad960544f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:16.614906+00:00
-- url     : https://prove2.me/theorems/951fe4f0-0d00-56ee-b2c3-dd7251ad66cf
-- title:
--   P2 M Formalism L2 SG Pf Nc Val Vol UF gram eq  98aad960544f: P2 M Formalism L2 SG Pf Nc Val Vol UF gram eq  98aad960544f
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Val Vol UF gram eq  98aad960544f construction uses the P2 M Formalism L2 SG Pf Nc Val Vol UF gram eq  98aad960544f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolUTF.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolUTF.lean#L66-L71

import Mathlib
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_66.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTyp
import Definitions.hex_89.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTF
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcVal.VolUF
variable {D : D7} (X : HidaSetting D)

theorem P2M_Formalism_L2_SG_Pf_NcVal_VolUF_gram_eq__98aad960544f (w : D.what₂.Word) (i j : Fin (D.R.rS + 1)) :
    gramE X.B.I.cm.sig X.B.I.J (F0 (frameOf X w)) i j =
      if i = Fin.last D.R.rS ∧ j = Fin.last D.R.rS then -(((D.mem w).A.T : ℕ) : X.B.I.E) else 0 := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcVal».«VolUF».«gram_eq'» := P2M_Formalism_L2_SG_Pf_NcVal_VolUF_gram_eq__98aad960544f
