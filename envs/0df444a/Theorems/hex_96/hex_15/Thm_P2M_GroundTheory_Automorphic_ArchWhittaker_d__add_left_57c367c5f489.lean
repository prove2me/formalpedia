-- Prove2me | Theorems.hex_96.hex_15.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_d__add_left_57c367c5f489
-- name    : P2M_GroundTheory_Automorphic_ArchWhittaker_d__add_left_57c367c5f489
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:21:33.083069+00:00
-- url     : https://prove2.me/theorems/96157009-b99c-41c3-9b1d-81f3d2628f5d
-- title:
--   P2 M Ground Theory Automorphic Arch Whittaker d  add left 57c367c5f489: P2 M Ground Theory Automorphic Arch Whittaker d  add left 57c367c5f489
-- statement:
--   The P2 M Ground Theory Automorphic Arch Whittaker d  add left 57c367c5f489 construction uses the P2 M Ground Theory Automorphic Arch Whittaker d  add left 57c367c5f489 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L143-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L143-L144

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

theorem P2M_GroundTheory_Automorphic_ArchWhittaker_d__add_left_57c367c5f489 (X Y : gl2) (u : H) : dπ σ (X + Y) u = dπ σ X u + dπ σ Y u := by sorry

alias «GroundTheory».«Automorphic».«ArchWhittaker».«dπ_add_left» := P2M_GroundTheory_Automorphic_ArchWhittaker_d__add_left_57c367c5f489
