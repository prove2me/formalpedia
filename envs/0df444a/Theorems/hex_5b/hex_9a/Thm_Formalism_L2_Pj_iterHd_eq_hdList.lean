-- Prove2me | Theorems.hex_5b.hex_9a.Thm_Formalism_L2_Pj_iterHd_eq_hdList
-- name    : Formalism.L2.Pj.iterHd_eq_hdList
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:31:01.313587+00:00
-- url     : https://prove2.me/theorems/5b9af3db-88bf-553f-825a-d57c606602f2
-- title:
--   Pj: iter Hd eq hd List
-- statement:
--   The Pj construction uses the iter Hd eq hd List property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftModelHolds.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftModelHolds.lean#L35-L39

import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelPf
import Definitions.hex_71.hex_ff.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelHolds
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

theorem Formalism.L2.Pj.iterHd_eq_hdList (l : List (Idx D j G.N →₀ ℕ)) (x : LamL (hsW hw)) :
    iterHd (hdL (hsW hw)) l x = hdList (hsW hw) l x := by sorry
