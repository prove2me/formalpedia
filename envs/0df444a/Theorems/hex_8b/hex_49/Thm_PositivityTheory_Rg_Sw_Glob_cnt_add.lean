-- Prove2me | Theorems.hex_8b.hex_49.Thm_PositivityTheory_Rg_Sw_Glob_cnt_add
-- name    : PositivityTheory.Rg.Sw.Glob.cnt_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:09:58.174017+00:00
-- url     : https://prove2.me/theorems/8b49d9b6-680b-534e-bf0e-7ae98fe3a102
-- title:
--   Glob: cnt add
-- statement:
--   The Glob construction uses the cnt add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/SigOKOf.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/SigOKOf.lean#L12-L16

import Definitions.hex_32.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SigAtLeast
import Definitions.hex_07.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SigOKOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob

theorem PositivityTheory.Rg.Sw.Glob.cnt_add {m : ℕ} (ε : Fin m → Bool) : cnt ε true + cnt ε false = m := by sorry
