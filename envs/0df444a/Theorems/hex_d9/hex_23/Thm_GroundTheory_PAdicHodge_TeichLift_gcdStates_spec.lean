-- Prove2me | Theorems.hex_d9.hex_23.Thm_GroundTheory_PAdicHodge_TeichLift_gcdStates_spec
-- name    : GroundTheory.PAdicHodge.TeichLift.gcdStates_spec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:45:52.490166+00:00
-- url     : https://prove2.me/theorems/d92394d0-7492-56d8-8f0b-5b663e6eab2e
-- title:
--   Teich Lift: gcd States spec
-- statement:
--   The Teich Lift construction uses the gcd States spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ToUntiltFieldEqZeroIff.lean#L282-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ToUntiltFieldEqZeroIff.lean#L282-L294

import Mathlib
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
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
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
variable (hRE : T.RootExists)
include hRE

theorem GroundTheory.PAdicHodge.TeichLift.gcdStates_spec (S0 : T.GcdSt ρ0) (k : ℕ) :
    S0.x = T.ptProd ρ0 ((List.range k).flatMap (T.gcdRemoved hRE S0)) * (T.gcdStates hRE S0 k).x ∧
      S0.y = T.ptProd ρ0 ((List.range k).flatMap (T.gcdRemoved hRE S0)) *
        (T.gcdStates hRE S0 k).y := by sorry
