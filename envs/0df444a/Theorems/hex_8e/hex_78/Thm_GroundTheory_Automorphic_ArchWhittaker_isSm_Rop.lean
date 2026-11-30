-- Prove2me | Theorems.hex_8e.hex_78.Thm_GroundTheory_Automorphic_ArchWhittaker_isSm_Rop
-- name    : GroundTheory.Automorphic.ArchWhittaker.isSm_Rop
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:51:01.46371+00:00
-- url     : https://prove2.me/theorems/8e78857f-3f65-5694-91fd-8badd33a24b3
-- title:
--   Arch Whittaker: is Sm Rop
-- statement:
--   The Arch Whittaker construction uses the is Sm Rop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L180-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L180-L182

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

theorem GroundTheory.Automorphic.ArchWhittaker.isSm_Rop {u : H} (hu : IsSm σ u) : IsSm σ (Rop σ u) := by sorry
