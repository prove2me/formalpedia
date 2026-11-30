-- Prove2me | Theorems.hex_bd.hex_a4.Thm_Formalism_MainNotions_G_ExtremalProjector_pp_cons
-- name    : Formalism.MainNotions.G.ExtremalProjector.pp_cons
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:55:43.6165+00:00
-- url     : https://prove2.me/theorems/bda43b6f-82b3-41ef-9e29-2a7c9ddd965f
-- title:
--   Extremal Projector: pp cons
-- statement:
--   The Extremal Projector construction uses the pp cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RaisingKillOfInterface.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RaisingKillOfInterface.lean#L19-L21

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_69.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RaisingKillOfInterface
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.ExtremalProjector.pp_cons (E : GLOps n K V) (mu : Fin n → ℤ) (ab : Fin n × Fin n) (l : List (Fin n × Fin n)) (T : ℕ) (x : V) :
    pp E mu (ab :: l) T x = ppFac E mu ab.1 ab.2 T (pp E mu l T x) := by sorry
