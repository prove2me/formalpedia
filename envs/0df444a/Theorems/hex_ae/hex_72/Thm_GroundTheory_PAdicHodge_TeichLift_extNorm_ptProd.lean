-- Prove2me | Theorems.hex_ae.hex_72.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_ptProd
-- name    : GroundTheory.PAdicHodge.TeichLift.extNorm_ptProd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:08:26.937933+00:00
-- url     : https://prove2.me/theorems/ae72612d-f56a-5c5c-948d-2452bca5cc63
-- title:
--   Teich Lift: ext Norm pt Prod
-- statement:
--   The Teich Lift construction uses the ext Norm pt Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PtEvalPtProdEqZeroOfMem.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PtEvalPtProdEqZeroOfMem.lean#L31-L37

import Mathlib
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Definitions.hex_32.hex_a4.Def_GroundTheory_PAdicHodge_ExtRobbaBezout
import Definitions.hex_49.hex_4a.Def_GroundTheory_PAdicHodge_PtEvalPtProdEqZeroOfMem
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
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0} [CompleteSpace L] [IsAlgClosed L]

theorem GroundTheory.PAdicHodge.TeichLift.extNorm_ptProd (l : List T.Pt) (s : Set.Ioc (0 : ℝ) ρ0) (hl : ∀ P ∈ l, T.ptRad P.1 ≤ s) :
    T.extNorm ρ0 s (T.ptProd ρ0 l) = (s : ℝ) ^ l.length := by sorry
