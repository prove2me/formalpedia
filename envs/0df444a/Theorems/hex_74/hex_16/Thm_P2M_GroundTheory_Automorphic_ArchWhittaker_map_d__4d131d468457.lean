-- Prove2me | Theorems.hex_74.hex_16.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_map_d__4d131d468457
-- name    : P2M_GroundTheory_Automorphic_ArchWhittaker_map_d__4d131d468457
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:21:09.015266+00:00
-- url     : https://prove2.me/theorems/74161624-a891-4d95-9ae9-543952823c51
-- title:
--   P2 M Ground Theory Automorphic Arch Whittaker map d  4d131d468457: P2 M Ground Theory Automorphic Arch Whittaker map d  4d131d468457
-- statement:
--   The P2 M Ground Theory Automorphic Arch Whittaker map d  4d131d468457 construction uses the P2 M Ground Theory Automorphic Arch Whittaker map d  4d131d468457 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L188-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L188-L190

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

theorem P2M_GroundTheory_Automorphic_ArchWhittaker_map_d__4d131d468457 {u : H} (hu : IsSm σ u) (g : FiltrationCocycleLiftCriterion) (X : gl2) :
    σ g (dπ σ X u) = dπ σ (hGL2.Ad g X) (σ g u) := by sorry

alias «GroundTheory».«Automorphic».«ArchWhittaker».«map_dπ» := P2M_GroundTheory_Automorphic_ArchWhittaker_map_d__4d131d468457
