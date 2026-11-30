-- Prove2me | Theorems.hex_db.hex_30.Thm_GlobalTheory_DbarChain_d01_comp_holomorphic
-- name    : GlobalTheory.DbarChain.d01_comp_holomorphic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:51:18.997943+00:00
-- url     : https://prove2.me/theorems/db30d411-7433-43f3-af02-43b3756da4a6
-- title:
--   Dbar Chain: d01 comp holomorphic
-- statement:
--   The Dbar Chain construction uses the d01 comp holomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D01CompHolomorphicMap.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D01CompHolomorphicMap.lean#L9-L20

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_ff.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D01CompHolomorphicMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.DbarChain

theorem GlobalTheory.DbarChain.d01_comp_holomorphic {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] (φ : E' → E) (H : E → ℂ) (b v : E')
    (hφ : DifferentiableAt ℂ φ b) (hH : DifferentiableAt ℝ H (φ b)) :
    d01 (fun c => H (φ c)) b v = d01 H (φ b) (fderiv ℂ φ b v) := by sorry
