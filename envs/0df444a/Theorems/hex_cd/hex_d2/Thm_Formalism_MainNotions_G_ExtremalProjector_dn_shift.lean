-- Prove2me | Theorems.hex_cd.hex_d2.Thm_Formalism_MainNotions_G_ExtremalProjector_dn_shift
-- name    : Formalism.MainNotions.G.ExtremalProjector.dn_shift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:18:36.622056+00:00
-- url     : https://prove2.me/theorems/cdd20817-0527-5ab9-ab8e-d4705dc2c3df
-- title:
--   Extremal Projector: dn shift
-- statement:
--   The Extremal Projector construction uses the dn shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/ProjectorCoeffSuccIndex.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/ProjectorCoeffSuccIndex.lean#L24-L30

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

theorem Formalism.MainNotions.G.ExtremalProjector.dn_shift (c k : ℕ) : (c + 1) * dn (c + 1) k = dn c (k + 1) := by sorry
