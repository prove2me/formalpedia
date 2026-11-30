-- Prove2me | Theorems.hex_9a.hex_0a.Thm_Formalism_L2_Pj_analyticOnNhd_dom
-- name    : Formalism.L2.Pj.analyticOnNhd_dom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:31:22.403637+00:00
-- url     : https://prove2.me/theorems/9a0a94b5-6af7-5541-83b7-7eed41e308a0
-- title:
--   Pj: analytic On Nhd dom
-- statement:
--   The Pj construction uses the analytic On Nhd dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/TieGenDense.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/TieGenDense.lean#L17-L28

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem Formalism.L2.Pj.analyticOnNhd_dom (X : Data E r) {F : Frame X.Ψ r → ℂ} (hF : DifferentiableOn ℂ F X.dom) :
    AnalyticOnNhd ℂ F X.dom := by sorry
