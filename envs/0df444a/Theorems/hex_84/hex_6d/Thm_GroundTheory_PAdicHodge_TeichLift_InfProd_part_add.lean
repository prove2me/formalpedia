-- Prove2me | Theorems.hex_84.hex_6d.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_part_add
-- name    : GroundTheory.PAdicHodge.TeichLift.InfProd.part_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:33:38.742117+00:00
-- url     : https://prove2.me/theorems/846d233f-00e5-5c92-9716-bd3e224114c9
-- title:
--   Inf Prod: part add
-- statement:
--   The Inf Prod construction uses the part add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/CauchySeqOfIncrements.lean#L234-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/CauchySeqOfIncrements.lean#L234-L236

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
open GroundTheory.PAdicHodge.TeichLift.InfProd
variable {T} (F : T.InfProd ρ0)

theorem GroundTheory.PAdicHodge.TeichLift.InfProd.part_add (k n : ℕ) : F.part (k + n) = F.part k * (F.shift k).part n := by sorry
