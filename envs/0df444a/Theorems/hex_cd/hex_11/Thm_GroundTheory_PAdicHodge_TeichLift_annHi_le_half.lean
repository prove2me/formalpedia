-- Prove2me | Theorems.hex_cd.hex_11.Thm_GroundTheory_PAdicHodge_TeichLift_annHi_le_half
-- name    : GroundTheory.PAdicHodge.TeichLift.annHi_le_half
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T06:49:33.106448+00:00
-- url     : https://prove2.me/theorems/cd11be6f-fbfd-5198-abfe-5fc56ef7b0d1
-- title:
--   Teich Lift: ann Hi le half
-- statement:
--   The Teich Lift construction uses the ann Hi le half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BoundOfEventuallyAntitone.lean#L135-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BoundOfEventuallyAntitone.lean#L135-L139

import Mathlib
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_1a.hex_ee.Def_GroundTheory_PAdicHodge_BoundOfEventuallyAntitone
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
variable (hRE : T.RootExists)
include hRE
omit hRE

theorem GroundTheory.PAdicHodge.TeichLift.annHi_le_half (k : ℕ) : annHi ρ0 k ≤ (ρ0 : ℝ) / 2 := by sorry
