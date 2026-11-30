-- Prove2me | Theorems.hex_9a.hex_2a.Thm_Formalism_MainNotions_Gaps_T0_emb_mono
-- name    : Formalism.MainNotions.Gaps.T0.emb_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:13:19.483448+00:00
-- url     : https://prove2.me/theorems/9a2ad20c-ba01-4653-bd3b-a0a23526595e
-- title:
--   T0: emb mono
-- statement:
--   The T0 construction uses the emb mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ThetaLeMsupOfSetC.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ThetaLeMsupOfSetC.lean#L28-L30

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.T0.emb_mono (X : PJ D B P j) (w : WeightFamilies.Wt D j) {N N' : Submodule (𝓞 B.KO) (B.Cusp j w)} (h : N ≤ N') :
    X.emb w N ≤ X.emb w N' := by sorry
