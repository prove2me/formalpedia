-- Prove2me | Theorems.hex_a8.hex_36.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_brNum
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_brNum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:29:56.047888+00:00
-- url     : https://prove2.me/theorems/a836b45d-a571-50fb-a3c4-08228a6af7ec
-- title:
--   Pf: ea br Num
-- statement:
--   The Pf construction uses the ea br Num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean#L252-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean#L252-L256

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_brNum {p : ℕ} [Fact p.Prime] (X : Sys p) : ea_BrNum X := by sorry
