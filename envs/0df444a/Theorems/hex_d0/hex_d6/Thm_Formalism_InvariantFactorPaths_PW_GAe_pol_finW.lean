-- Prove2me | Theorems.hex_d0.hex_d6.Thm_Formalism_InvariantFactorPaths_PW_GAe_pol_finW
-- name    : Formalism.InvariantFactorPaths.PW.GAe_pol_finW
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T23:17:13.461081+00:00
-- url     : https://prove2.me/theorems/d0d65cae-6d37-47ce-8a71-e6ab45ba0a7e
-- title:
--   PW: GAe pol fin W
-- statement:
--   The PW construction uses the GAe pol fin W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/TraceIsometryWeights/SchurTraceProofs/WeightCompApply.lean#L234-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/TraceIsometryWeights/SchurTraceProofs/WeightCompApply.lean#L234-L246

import Definitions.hex_33.hex_1e.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_HasLatBasis
import Definitions.hex_e1.hex_b9.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_WeightCompApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.PW
open Formalism.GM.M Formalism.GM.DimensionMonotonicity MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {N r n : ℕ}

theorem Formalism.InvariantFactorPaths.PW.GAe_pol_finW (LL L2 : Letters N) (j : ℕ) (e : Fin n ↪o Fin r) :
    (GAe p LL j e).FinW (Pol p r L2) := by sorry
