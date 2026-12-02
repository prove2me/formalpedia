-- Prove2me | Theorems.hex_d4.hex_af.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_HfIntRec_of_gen
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.HfIntRec_of_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:54:37.668483+00:00
-- url     : https://prove2.me/theorems/d4af6179-3666-4ac9-b08c-91236e5386cb
-- title:
--   Integral Lattice Density: Hf Int Rec of gen
-- statement:
--   The Integral Lattice Density construction uses the Hf Int Rec of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfGen.lean#L114-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfGen.lean#L114-L119

import Mathlib
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.HfIntRec_of_gen (h : HfGenRec) : HfIntRec := by sorry
