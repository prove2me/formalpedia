-- Prove2me | Theorems.hex_bb.hex_b5.Thm_Formalism_InvariantFactorPaths_PW_isoW_eq_bot
-- name    : Formalism.InvariantFactorPaths.PW.isoW_eq_bot
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:42:28.015786+00:00
-- url     : https://prove2.me/theorems/bbb5a966-6eb4-40b8-99cd-0b07a07aadcf
-- title:
--   PW: iso W eq bot
-- statement:
--   The PW construction uses the iso W eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/TraceIsometryWeights/SchurTraceProofs/PolLeISupIsoW.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/TraceIsometryWeights/SchurTraceProofs/PolLeISupIsoW.lean#L13-L22

import Definitions.hex_e8.hex_a0.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_LatData
import Definitions.hex_79.hex_75.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_StatementB
import Definitions.hex_0f.hex_dd.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_StatementC
import Definitions.hex_02.hex_9c.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_PolLeISupIsoW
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
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {n : ℕ}

theorem Formalism.InvariantFactorPaths.PW.isoW_eq_bot (G : GlW K V n) (W : Submodule K V) {S : Finset (Fin n → ℤ)}
    (hS : ∀ x ∈ W, ∀ μ ∉ S, G.comp μ x = 0) {μ : Fin n → ℤ} (hμ : μ ∉ S) : IsoW G W μ = ⊥ := by sorry
