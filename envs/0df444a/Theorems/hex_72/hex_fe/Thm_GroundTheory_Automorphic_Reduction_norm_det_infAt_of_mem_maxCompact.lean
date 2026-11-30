-- Prove2me | Theorems.hex_72.hex_fe.Thm_GroundTheory_Automorphic_Reduction_norm_det_infAt_of_mem_maxCompact
-- name    : GroundTheory.Automorphic.Reduction.norm_det_infAt_of_mem_maxCompact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:44:24.302498+00:00
-- url     : https://prove2.me/theorems/72fe5b28-19d9-54b4-be3f-a8bff43cdcd6
-- title:
--   Reduction: norm det inf At of mem max Compact
-- statement:
--   The Reduction construction uses the norm det inf At of mem max Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/NormDetDiagUnitsPosRealToUnits.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/NormDetDiagUnitsPosRealToUnits.lean#L53-L55

import Mathlib
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.Reduction.norm_det_infAt_of_mem_maxCompact {k : AdelicGLn.AdelicGL K n} (hk : k ∈ maxCompact)
    (w : InfinitePlace K) : ‖(infAt w k : Matrix (Fin n) (Fin n) w.Completion).det‖ = 1 := by sorry
