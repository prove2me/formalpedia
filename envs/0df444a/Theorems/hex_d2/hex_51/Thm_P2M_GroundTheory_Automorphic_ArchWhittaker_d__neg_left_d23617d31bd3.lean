-- Prove2me | Theorems.hex_d2.hex_51.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_d__neg_left_d23617d31bd3
-- name    : P2M_GroundTheory_Automorphic_ArchWhittaker_d__neg_left_d23617d31bd3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:10:28.941354+00:00
-- url     : https://prove2.me/theorems/d25163d8-2082-53c5-83b3-5986c80c921b
-- title:
--   P2 M Ground Theory Automorphic Arch Whittaker d  neg left d23617d31bd3: P2 M Ground Theory Automorphic Arch Whittaker d  neg left d23617d31bd3
-- statement:
--   The P2 M Ground Theory Automorphic Arch Whittaker d  neg left d23617d31bd3 construction uses the P2 M Ground Theory Automorphic Arch Whittaker d  neg left d23617d31bd3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L149-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L149-L150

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

theorem P2M_GroundTheory_Automorphic_ArchWhittaker_d__neg_left_d23617d31bd3 (X : gl2) (u : H) : dπ σ (-X) u = -dπ σ X u := by sorry

alias «GroundTheory».«Automorphic».«ArchWhittaker».«dπ_neg_left» := P2M_GroundTheory_Automorphic_ArchWhittaker_d__neg_left_d23617d31bd3
