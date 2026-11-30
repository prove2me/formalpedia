-- Prove2me | Theorems.hex_be.hex_46.Thm_Formalism_MainNotions_G_ExtremalProjector_projector_coeff_succ_index
-- name    : Formalism.MainNotions.G.ExtremalProjector.projector_coeff_succ_index
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:33:05.85314+00:00
-- url     : https://prove2.me/theorems/be46ee0f-c5e3-5c7b-9d31-bc9d2aee1834
-- title:
--   Extremal Projector: projector coeff succ index
-- statement:
--   The Extremal Projector construction uses the projector coeff succ index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/ProjectorCoeffSuccIndex.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/ProjectorCoeffSuccIndex.lean#L42-L51

import Definitions.hex_96.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_PfTrunc
import Definitions.hex_3c.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorCoeffSuccIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Nat
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable (K : Type*) [Field K] [CharZero K]

theorem Formalism.MainNotions.G.ExtremalProjector.projector_coeff_succ_index (c j : ℕ) : al K c (j + 1) * ((j : K) + 1) = - al K (c + 1) j / ((c : K) + 1) := by sorry
