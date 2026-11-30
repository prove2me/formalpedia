-- Prove2me | Theorems.hex_d2.hex_8c.Thm_GlobalTheory_DeformedSum_Bound_defCoord_lower
-- name    : GlobalTheory.DeformedSum.Bound.defCoord_lower
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:00:40.782736+00:00
-- url     : https://prove2.me/theorems/d28ccbf1-ba8e-4058-8245-2e31f6fc9d9b
-- title:
--   Bound: def Coord lower
-- statement:
--   The Bound construction uses the def Coord lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeformedProductDerivativeTermNormLeUniform.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeformedProductDerivativeTermNormLeUniform.lean#L13-L19

import Mathlib
import Definitions.hex_02.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DTermOrigin
import Definitions.hex_4c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdNormSq
import Definitions.hex_14.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeformedProductDerivativeTermNormLeUniform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates GlobalTheory.DeformedSum
open GlobalTheory GlobalTheory.DeformedSum GlobalTheory.DeformedSum.Bound
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]

theorem GlobalTheory.DeformedSum.Bound.defCoord_lower (φ : I → E →+* ℂ) (z : I → ℂ) (x : E) (i : I) {r : ℝ} (hz : ‖z i‖ ≤ r) :
    (1 - r) * ‖φ i x‖ ≤ ‖defCoord φ z x i‖ := by sorry
