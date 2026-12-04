-- Prove2me | Theorems.hex_4b.hex_60.Thm_GlobalTheory_HolDS_strictAnti_holEnt
-- name    : GlobalTheory.HolDS.strictAnti_holEnt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:12:58.815928+00:00
-- url     : https://prove2.me/theorems/4b601656-8508-5dde-b099-8d768ab0d813
-- title:
--   Hol DS: strict Anti hol Ent
-- statement:
--   The Hol DS construction uses the strict Anti hol Ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HolomorphicDiscreteSeries.lean#L163-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HolomorphicDiscreteSeries.lean#L163-L180

import Mathlib
import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants Formalism.L2.Theta
open GlobalTheory GlobalTheory.HolDS
open Formalism.L2.NTheta
variable {n : ℕ}
variable {p q : ℕ} {κ : Fin p ⊕ Fin q → ℤ}

theorem GlobalTheory.HolDS.strictAnti_holEnt (h : HolOK p q κ) :
    StrictAnti fun c : Fin (p + q) => holEnt p q κ (finSumFinEquiv.symm c) := by sorry
