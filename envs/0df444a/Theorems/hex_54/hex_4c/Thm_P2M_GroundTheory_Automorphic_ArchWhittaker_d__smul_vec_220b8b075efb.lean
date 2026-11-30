-- Prove2me | Theorems.hex_54.hex_4c.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_d__smul_vec_220b8b075efb
-- name    : P2M_GroundTheory_Automorphic_ArchWhittaker_d__smul_vec_220b8b075efb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:10:32.590758+00:00
-- url     : https://prove2.me/theorems/544ca64e-ccfa-5ab2-af91-b497ce67a755
-- title:
--   P2 M Ground Theory Automorphic Arch Whittaker d  smul vec 220b8b075efb: P2 M Ground Theory Automorphic Arch Whittaker d  smul vec 220b8b075efb
-- statement:
--   The P2 M Ground Theory Automorphic Arch Whittaker d  smul vec 220b8b075efb construction uses the P2 M Ground Theory Automorphic Arch Whittaker d  smul vec 220b8b075efb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L192-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L192-L193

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

theorem P2M_GroundTheory_Automorphic_ArchWhittaker_d__smul_vec_220b8b075efb {u : H} (hu : IsSm σ u) (c : ℂ) (X : gl2) : dπ σ X (c • u) = c • dπ σ X u := by sorry

alias «GroundTheory».«Automorphic».«ArchWhittaker».«dπ_smul_vec» := P2M_GroundTheory_Automorphic_ArchWhittaker_d__smul_vec_220b8b075efb
