-- Prove2me | Theorems.hex_bd.hex_62.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_sum_le
-- name    : GroundTheory.PAdicHodge.TeichLift.annNorm_sum_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:07:19.593482+00:00
-- url     : https://prove2.me/theorems/bd629295-32c5-55d8-99a3-79e6b362a81e
-- title:
--   Teich Lift: ann Norm sum le
-- statement:
--   The Teich Lift construction uses the ann Norm sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L29-L38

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

theorem GroundTheory.PAdicHodge.TeichLift.annNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → T.Ann ρ0 σ0) (r : AnnRad ρ0 σ0) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i ∈ s, T.annNorm ρ0 σ0 r (f i) ≤ M) :
    T.annNorm ρ0 σ0 r (∑ i ∈ s, f i) ≤ M := by sorry
