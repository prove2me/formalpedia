-- Prove2me | Theorems.hex_cf.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_ClsTieOfTied_of_frames
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ClsTieOfTied_of_frames
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:56:11.451716+00:00
-- url     : https://prove2.me/theorems/cf388c8e-5963-596d-a6f3-ac0d5f2dbce0
-- title:
--   Trace Integrality: Cls Tie Of Tied of frames
-- statement:
--   The Trace Integrality construction uses the Cls Tie Of Tied of frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieAll.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieAll.lean#L24-L27

import Definitions.hex_4c.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieP
import Definitions.hex_b2.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ClsTieOfTied_of_frames
    (hF : ∀ D : D7, Formalism.L2.Herm.FullTied D → ∀ u i, i ≤ D.R.m → FramesStep D u i)
    (hP : ∀ (D : D7) (X : Formalism.L2.Herm.FullTied D) u, FramesP X u) : ClassCompatibilityOfRowCompatibility := by sorry
