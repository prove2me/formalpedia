-- Prove2me | Theorems.hex_a3.hex_3c.Thm_Formalism_IndefR_principalLevelFrame_toU_ofU
-- name    : Formalism.IndefR.principalLevelFrame.toU_ofU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:23:43.656471+00:00
-- url     : https://prove2.me/theorems/a33c0f47-2cf1-511e-a878-7d4b094c9fd1
-- title:
--   principal Level Frame: to U of U
-- statement:
--   The principal Level Frame construction uses the to U of U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinIndepOfOrth.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinIndepOfOrth.lean#L52-L53

import Definitions.hex_81.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_IsotInLeOfIntw
import Definitions.hex_c2.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_LinIndepOfOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem Formalism.IndefR.principalLevelFrame.toU_ofU {U : Submodule ℂ (Formalism.AUTREP.GAf L n → ℂ)} (u : U) : toU (ofU u) = u := by sorry
