-- Prove2me | Theorems.hex_d1.hex_e4.Thm_Formalism_L2_Pj_locRing_of
-- name    : Formalism.L2.Pj.locRing_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:38:50.862213+00:00
-- url     : https://prove2.me/theorems/d1e459e9-bef5-5353-9071-5463085adda2
-- title:
--   Pj: loc Ring of
-- statement:
--   The Pj construction uses the loc Ring of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LocRingPf.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LocRingPf.lean#L39-L41

import Definitions.hex_39.hex_3a.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftInSt
import Definitions.hex_b3.hex_97.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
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
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j}

theorem Formalism.L2.Pj.locRing_of {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
    (h1 : ESecSt G la) (h2 : LocStructSt G la) : LocRingSt G la := by sorry
