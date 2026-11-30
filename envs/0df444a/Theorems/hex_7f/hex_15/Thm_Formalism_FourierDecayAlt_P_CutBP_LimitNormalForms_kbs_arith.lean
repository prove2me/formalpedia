-- Prove2me | Theorems.hex_7f.hex_15.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_kbs_arith
-- name    : Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.kbs_arith
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:45:54.145912+00:00
-- url     : https://prove2.me/theorems/7f151ca6-38e8-4b9b-bda4-4a8b689780c0
-- title:
--   Limit Normal Forms: kbs arith
-- statement:
--   The Limit Normal Forms construction uses the kbs arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/HatKBSOf.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/HatKBSOf.lean#L12-L24

import Definitions.hex_85.hex_0d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatProd
import Definitions.hex_70.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDJDJComm
import Definitions.hex_2c.hex_c2.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatKBSOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
open Formalism.FourierDecayAlt.P.CutMP

theorem Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.kbs_arith (R n N o A : ℝ) (hR : 0 ≤ R) (hn : 1 ≤ n) (hN : 0 ≤ N) (ho : o ≤ N * n)
    (hA : 18 * (R + 1) ^ 4 * (N * n ^ 2 + n ^ 3) ≤ A) : 12 * (R + 1) * n ^ 2 + 6 * R * o + 0 ≤ A := by sorry
