-- Prove2me | Theorems.hex_b1.hex_bd.Thm_Formalism_L2_Pj_stab_of_hdInt
-- name    : Formalism.L2.Pj.stab_of_hdInt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:43:11.212434+00:00
-- url     : https://prove2.me/theorems/b1bdf53c-c05c-5ed8-b649-19e3c0a60024
-- title:
--   Pj: stab of hd Int
-- statement:
--   The Pj construction uses the stab of hd Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftModelPf.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftModelPf.lean#L70-L75

import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec
import Definitions.hex_b3.hex_97.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
import Definitions.hex_31.hex_6e.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftRG
import Definitions.hex_c5.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftUnit
import Definitions.hex_39.hex_3a.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftInSt
import Definitions.hex_29.hex_d1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelSt
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelPf
import Theorems.hex_9f.hex_91.Thm_Formalism_L2_Pj_hdL_zero
import Theorems.hex_ae.hex_9f.Thm_Formalism_L2_Pj_hdW_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la} (hw : ∀ ζ, FromW ζ (y ζ))

theorem Formalism.L2.Pj.stab_of_hdInt {x : Lw (xplus X E hM) la G.w} (hx : HdIntAt (hsW hw) x) :
    ιW (hsW hw) x ∈ stabSub (hdL_zero (hsW hw)) (hdW_mul (hsW hw))
      (intSub (fun ζ => (hsW hw ζ).T) (evL (hsW hw))) := by sorry
