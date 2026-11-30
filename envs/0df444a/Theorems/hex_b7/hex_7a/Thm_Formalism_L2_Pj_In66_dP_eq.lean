-- Prove2me | Theorems.hex_b7.hex_7a.Thm_Formalism_L2_Pj_In66_dP_eq
-- name    : Formalism.L2.Pj.In66.dP_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:38:42.913316+00:00
-- url     : https://prove2.me/theorems/b77a92a5-d25b-5252-8367-310d5e8f88dd
-- title:
--   In66: d P eq
-- statement:
--   The In66 construction uses the d P eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PhiSetPullSub.lean#L91-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PhiSetPullSub.lean#L91-L96

import Definitions.hex_48.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_ResChPrime
import Definitions.hex_89.hex_0a.Def_Formalism_LocalToGlobal_ProjectiveLattices_PhiSetPullSub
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
open Formalism.BasicNotions Formalism.MainNotions NumberField
open Formalism.L2.Pj.In66
variable {D : D7} {Q : Par D} (G : In66 Q)

theorem Formalism.L2.Pj.In66.dP_eq (hL : G.PinLat) {j : ℕ} (hj : 1 ≤ j) (hm : j < D.R.m) {la : IsDedekindDomain.HeightOneSpectrum (𝓞 Q.c.F)}
    {z : PointsOfFlagModel.Pt (G.Tw j (WeightAlgebra.resCh la)) .yy} (hz : G.IsAlgPt j la z) {η} (hr : G.rel j (WeightAlgebra.resCh la) η z)
    (A : DatAt ((G.Tw j (WeightAlgebra.resCh la)).Y z.1) z.2.2.1) :
    (G.P.loc (G.dat j) (WeightAlgebra.resCh la)).dP η = Module.finrank ℤ A.Ylat := by sorry
