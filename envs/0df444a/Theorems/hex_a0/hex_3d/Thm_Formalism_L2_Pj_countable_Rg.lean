-- Prove2me | Theorems.hex_a0.hex_3d.Thm_Formalism_L2_Pj_countable_Rg
-- name    : Formalism.L2.Pj.countable_Rg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:31:23.091999+00:00
-- url     : https://prove2.me/theorems/a03d720a-5911-5df4-b8e4-8432066c4c15
-- title:
--   Pj: countable Rg
-- statement:
--   The Pj construction uses the countable Rg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/TieGenDense.lean#L66-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/TieGenDense.lean#L66-L88

import Definitions.hex_85.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieRecog
import Definitions.hex_21.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GGConn
import Definitions.hex_c1.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLA
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieGenDense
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
  ReciprocityTheory.ChartRestriction.G.T0 Filter Topology
variable {D : D7} {T : Top D}

theorem Formalism.L2.Pj.countable_Rg (h : LawsP T) {j : ℕ} (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
    (Z : Comp (T.Q.Xo j) T.Q.c) : (RgR h hj hG Z : Set (AC Z)).Countable := by sorry
