-- Prove2me | Theorems.hex_a1.hex_6d.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_d__lW_of_mem_38d76d499ba4
-- name    : P2M_GroundTheory_Automorphic_ArchWhittaker_d__lW_of_mem_38d76d499ba4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:15:24.389873+00:00
-- url     : https://prove2.me/theorems/a16da42c-690f-52cf-92a9-30d73e7668ba
-- title:
--   P2 M Ground Theory Automorphic Arch Whittaker d  l W of mem 38d76d499ba4: P2 M Ground Theory Automorphic Arch Whittaker d  l W of mem 38d76d499ba4
-- statement:
--   The P2 M Ground Theory Automorphic Arch Whittaker d  l W of mem 38d76d499ba4 construction uses the P2 M Ground Theory Automorphic Arch Whittaker d  l W of mem 38d76d499ba4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L155-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L155-L166

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}

theorem P2M_GroundTheory_Automorphic_ArchWhittaker_d__lW_of_mem_38d76d499ba4 {k : ℤ} {u : H} (hu : IsSm σ u) (hk : u ∈ weightSpace σ k) :
    dπ σ lW u = ((k : ℂ) * I) • u := by sorry

alias «GroundTheory».«Automorphic».«ArchWhittaker».«dπ_lW_of_mem» := P2M_GroundTheory_Automorphic_ArchWhittaker_d__lW_of_mem_38d76d499ba4
