-- Prove2me | Theorems.hex_77.hex_02.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extNorm_untwist_pow_le
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.extNorm_untwist_pow_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:34:48.138228+00:00
-- url     : https://prove2.me/theorems/77021ac3-c97c-5321-8e48-4b448c08717c
-- title:
--   Teich Frob: ext Norm untwist pow le
-- statement:
--   The Teich Frob construction uses the ext Norm untwist pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L147-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L147-L158

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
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
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob) {n : ℕ}
variable {F}
variable {ρ : Set.Ioo (0 : ℝ) 1} (A : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (N : ℕ)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.extNorm_untwist_pow_le (A' : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (w : Fin n → T.RobbaExt ρ)
    (s : Set.Ioc (0 : ℝ) (F.rootRadius ρ)) {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hA : ∀ i j, T.extNorm ρ (F.powRadRoot s) (A' i j) ≤ K)
    (hw : ∀ j, T.extNorm ρ (F.powRadRoot s) (w j) ≤ M) (i : Fin n) :
    T.extNorm (F.rootRadius ρ) s (F.untwist A' N w i) ^ p ^ F.a ≤
      ((s : ℝ) ^ p ^ F.a) ^ N * (K * M) := by sorry
