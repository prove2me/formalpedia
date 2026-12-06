-- Prove2me | Theorems.hex_d5.hex_38.Thm_GlobalTheory_StdReps_val_det_le
-- name    : GlobalTheory.StdReps.val_det_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:20:16.062825+00:00
-- url     : https://prove2.me/theorems/d53860cc-1989-5223-b4e2-f809333619ff
-- title:
--   Std Reps: val det le
-- statement:
--   The Std Reps construction uses the val det le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUnitaryCarries.lean#L241-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUnitaryCarries.lean#L241-L253

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [StarRing E]

theorem GlobalTheory.StdReps.val_det_le {P : HeightOneSpectrum (𝓞 E)} {g : Sp E n →ₗ[E] Sp E n}
    (hg : ∀ x ∈ stdAt E n P, g x ∈ stdAt E n P) : P.valuation E (LinearMap.det g) ≤ 1 := by sorry
