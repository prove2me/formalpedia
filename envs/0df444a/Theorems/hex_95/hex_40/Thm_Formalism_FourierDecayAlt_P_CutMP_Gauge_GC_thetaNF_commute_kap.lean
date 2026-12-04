-- Prove2me | Theorems.hex_95.hex_40.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_thetaNF_commute_kap
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.thetaNF_commute_kap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:17:49.280407+00:00
-- url     : https://prove2.me/theorems/9540ff7a-763e-5ff5-aa02-7b9c82831be9
-- title:
--   GC: theta NF commute kap
-- statement:
--   The GC construction uses the theta NF commute kap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRotCut.lean#L125-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRotCut.lean#L125-L138

import Definitions.hex_04.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefTraceCut
import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.thetaNF_commute_kap (P : M.Par) {𝒜 : Type} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] (d : Q.NFData P 𝒜)
    (hR : d.Rel) (f : M.Ty P → ℂ) : Commute (d.κ f) (ThetaNF P d) := by sorry
