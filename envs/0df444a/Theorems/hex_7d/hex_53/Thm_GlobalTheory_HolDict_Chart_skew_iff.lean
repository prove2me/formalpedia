-- Prove2me | Theorems.hex_7d.hex_53.Thm_GlobalTheory_HolDict_Chart_skew_iff
-- name    : GlobalTheory.HolDict.Chart.skew_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:04:33.185009+00:00
-- url     : https://prove2.me/theorems/7d533466-9513-547a-acea-4197a9a5b111
-- title:
--   Chart: skew iff
-- statement:
--   The Chart construction uses the skew iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjInvol.lean#L198-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjInvol.lean#L198-L206

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpData
import Definitions.hex_d3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjInvol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.HolDict GlobalTheory.SmoothForms NormedSpace
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.Chart
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {Hm : ι → Mt n} (hH : ∀ τ, (Hm τ).IsHermitian ∧ (Hm τ).det ≠ 0)
include hH
omit [DecidableEq ι]

theorem GlobalTheory.HolDict.Chart.skew_iff (X : Alg n ι) : adj Hm X = -X ↔ ∀ τ, X τ ∈ lieH (Hm τ) := by sorry
