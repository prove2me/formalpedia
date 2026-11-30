-- Prove2me | Theorems.hex_d4.hex_11.Thm_GroundTheory_Automorphic_ArchWhittaker_isSm_map
-- name    : GroundTheory.Automorphic.ArchWhittaker.isSm_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:00:41.569882+00:00
-- url     : https://prove2.me/theorems/d4113ce3-1027-4049-a992-8d1878ae3994
-- title:
--   Arch Whittaker: is Sm map
-- statement:
--   The Arch Whittaker construction uses the is Sm map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L19-L20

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
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)

theorem GroundTheory.Automorphic.ArchWhittaker.isSm_map {v : H} (hv : IsSm σ v) (g : FiltrationCocycleLiftCriterion) : IsSm σ (σ g v) := by sorry
