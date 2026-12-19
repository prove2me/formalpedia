-- Prove2me | Theorems.hex_cd.hex_c3.Thm_GroundTheory_PAdicHodge_TeichLift_norm_ptEvalB_of_dom
-- name    : GroundTheory.PAdicHodge.TeichLift.norm_ptEvalB_of_dom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:07:17.566643+00:00
-- url     : https://prove2.me/theorems/cdc36c1e-ec51-5ef0-9fbe-d12830dda0c6
-- title:
--   Teich Lift: norm pt Eval B of dom
-- statement:
--   The Teich Lift construction uses the norm pt Eval B of dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L373-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L373-L396

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}

theorem GroundTheory.PAdicHodge.TeichLift.norm_ptEvalB_of_dom {ξ : T.int} (hξ : T.IsPrimOne ξ) {b : T.B}
    (hb : ConvergesAt (T.coeffB b) (T.ptRad ξ)) (hb0 : T.coeffB b ≠ 0)
    (hli : lowIndex (T.coeffB b) (T.ptRad ξ) = highIndex (T.coeffB b) (T.ptRad ξ)) :
    ‖T.ptEvalB hξ b‖ = gaussNorm (T.coeffB b) (T.ptRad ξ) := by sorry
