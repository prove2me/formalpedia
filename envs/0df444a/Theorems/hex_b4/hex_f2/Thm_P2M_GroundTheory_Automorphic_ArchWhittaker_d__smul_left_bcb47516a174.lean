-- Prove2me | Theorems.hex_b4.hex_f2.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_d__smul_left_bcb47516a174
-- name    : P2M_GroundTheory_Automorphic_ArchWhittaker_d__smul_left_bcb47516a174
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:20:27.471229+00:00
-- url     : https://prove2.me/theorems/b4f23d14-d9a9-5d08-838f-da7c04a59fa4
-- title:
--   P2 M Ground Theory Automorphic Arch Whittaker d  smul left bcb47516a174: P2 M Ground Theory Automorphic Arch Whittaker d  smul left bcb47516a174
-- statement:
--   The P2 M Ground Theory Automorphic Arch Whittaker d  smul left bcb47516a174 construction uses the P2 M Ground Theory Automorphic Arch Whittaker d  smul left bcb47516a174 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L146-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L146-L147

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

theorem P2M_GroundTheory_Automorphic_ArchWhittaker_d__smul_left_bcb47516a174 (r : ℝ) (X : gl2) (u : H) : dπ σ (r • X) u = r • dπ σ X u := by sorry

alias «GroundTheory».«Automorphic».«ArchWhittaker».«dπ_smul_left» := P2M_GroundTheory_Automorphic_ArchWhittaker_d__smul_left_bcb47516a174
