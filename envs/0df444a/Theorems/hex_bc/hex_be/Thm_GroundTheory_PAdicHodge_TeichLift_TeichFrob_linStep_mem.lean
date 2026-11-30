-- Prove2me | Theorems.hex_bc.hex_be.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_linStep_mem
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.linStep_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:10:44.686795+00:00
-- url     : https://prove2.me/theorems/bcbe27aa-8532-5641-ae83-33437b19369a
-- title:
--   Teich Frob: lin Step mem
-- statement:
--   The Teich Frob construction uses the lin Step mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMLinear.lean#L20-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMLinear.lean#L20-L37

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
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
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.linStep_mem {α γ y x : Γ} {n : ℕ}
    (hx : α * F.φ x - γ * x - y ∈ Ideal.span {T.π ^ n}) {t : L}
    (ht : T.red α * T.red F.u ^ n * t ^ p ^ F.a - T.red γ * t +
      T.coeff (α * F.φ x - γ * x - y) n = 0) :
    α * F.φ (x + T.π ^ n * T.teich t) - γ * (x + T.π ^ n * T.teich t) - y ∈
      Ideal.span {T.π ^ (n + 1)} := by sorry
