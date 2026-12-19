-- Prove2me | Theorems.hex_57.hex_bd.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_sub_monoB_lt
-- name    : GroundTheory.PAdicHodge.TeichLift.gaussNorm_sub_monoB_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:07:20.196149+00:00
-- url     : https://prove2.me/theorems/57bd2f31-9817-59ab-acc5-e3758067f89e
-- title:
--   Teich Lift: gauss Norm sub mono B lt
-- statement:
--   The Teich Lift construction uses the gauss Norm sub mono B lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L243-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L243-L269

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

theorem GroundTheory.PAdicHodge.TeichLift.gaussNorm_sub_monoB_lt {b : T.B} {s : ℝ} (hs0 : 0 < s) (hb : ConvergesAt (T.coeffB b) s)
    (hb0 : T.coeffB b ≠ 0) (hli : lowIndex (T.coeffB b) s = highIndex (T.coeffB b) s) :
    gaussNorm (T.coeffB (b - T.monoB (lowIndex (T.coeffB b) s) (T.coeffB b (lowIndex (T.coeffB b) s)))) s <
      gaussNorm (T.coeffB b) s := by sorry
