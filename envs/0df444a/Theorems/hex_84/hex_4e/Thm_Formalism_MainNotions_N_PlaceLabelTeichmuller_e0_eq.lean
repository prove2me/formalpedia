-- Prove2me | Theorems.hex_84.hex_4e.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_e0_eq
-- name    : Formalism.MainNotions.N.PlaceLabelTeichmuller.e0_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:22:34.448083+00:00
-- url     : https://prove2.me/theorems/844e1f38-aa91-510f-b4d6-48e03271b5f3
-- title:
--   Place Label Teichmuller: e0 eq
-- statement:
--   The Place Label Teichmuller construction uses the e0 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L447-L460
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L447-L460

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
variable (D : D7)
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.factG
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.neZeroG
variable [DecidableEq (Σ k : Fin 2, D.nd.PlG k)]

theorem Formalism.MainNotions.N.PlaceLabelTeichmuller.e0_eq : D.ntypes.e0 = eGood (ESer D) (goodVec D) := by sorry
