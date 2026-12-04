-- Prove2me | Theorems.hex_8f.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_framesStep_of_gen
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.framesStep_of_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:10:02.137771+00:00
-- url     : https://prove2.me/theorems/8f1261c4-3e56-5530-b67c-9c9f3c00eb7a
-- title:
--   Trace Integrality: frames Step of gen
-- statement:
--   The Trace Integrality construction uses the frames Step of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrames.lean#L73-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrames.lean#L73-L97

import Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
import Definitions.hex_b2.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieAll
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_49.hex_7e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
open Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.framesStep_of_gen {D : D7} (X : FullTied D) (u : D.what₂.Word) (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ D.R.m)
    (hgen : GenMod (dualL D.sp.cm (D.sp.X i) (X.base.lev u i h1 hm).Lb)
      (Formalism.MainNotions.flipTwoThree.Tu D u * D.host.g 0 * D.host.g 1)) : FramesStep D u i := by sorry
