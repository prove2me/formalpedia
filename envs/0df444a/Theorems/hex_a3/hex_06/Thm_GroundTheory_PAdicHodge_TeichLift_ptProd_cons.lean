-- Prove2me | Theorems.hex_a3.hex_06.Thm_GroundTheory_PAdicHodge_TeichLift_ptProd_cons
-- name    : GroundTheory.PAdicHodge.TeichLift.ptProd_cons
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:31:08.582212+00:00
-- url     : https://prove2.me/theorems/a3068741-6dc4-5601-90fb-763c8c4c000c
-- title:
--   Teich Lift: pt Prod cons
-- statement:
--   The Teich Lift construction uses the pt Prod cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/CauchySeqOfIncrements.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/CauchySeqOfIncrements.lean#L29-L31

import Mathlib
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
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
variable {ρ0 : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.TeichLift.ptProd_cons (P : T.Pt) (l : List T.Pt) :
    T.ptProd ρ0 (P :: l) = T.ξExt P.1 ρ0 * T.ptProd ρ0 l := by sorry
