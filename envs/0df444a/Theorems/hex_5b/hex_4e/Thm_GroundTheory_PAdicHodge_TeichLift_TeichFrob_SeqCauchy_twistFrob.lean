-- Prove2me | Theorems.hex_5b.hex_4e.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_SeqCauchy_twistFrob
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.SeqCauchy.twistFrob
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:25:25.125856+00:00
-- url     : https://prove2.me/theorems/5b4e0cea-823c-5dbb-a378-42d432be5310
-- title:
--   Seq Cauchy: twist Frob
-- statement:
--   The Seq Cauchy construction uses the twist Frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigen.lean#L293-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigen.lean#L293-L302

import Mathlib
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob) {n : ℕ}
variable {F}
variable {ρ : Set.Ioo (0 : ℝ) 1} (A : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (N : ℕ)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.SeqCauchy.twistFrob {τ : Set.Ioo (0 : ℝ) 1}
    (hτ : ((F.powRadius τ : Set.Ioo (0 : ℝ) 1) : ℝ) ≤ ρ) {x : ℕ → Fin n → T.RobbaExt τ}
    {r : Set.Ioc (0 : ℝ) τ} (hx : SeqCauchy x r) :
    SeqCauchy (fun J => F.twistFrob A N τ hτ (x J)) (F.powRad r) := by sorry
