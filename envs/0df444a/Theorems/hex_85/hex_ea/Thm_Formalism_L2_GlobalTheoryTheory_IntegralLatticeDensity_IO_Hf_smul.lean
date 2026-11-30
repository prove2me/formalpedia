-- Prove2me | Theorems.hex_85.hex_ea.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_smul
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.Hf_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T09:04:37.256829+00:00
-- url     : https://prove2.me/theorems/85ea0095-45bf-4c9f-8f50-03b7e02729b2
-- title:
--   IO: Hf smul
-- statement:
--   The IO construction uses the Hf smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfGen.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfGen.lean#L48-L56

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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.Hf_smul (T : Tor D) (u u' : ℂ) (x y : VC D N N') :
    Hf D T (u • x) (u' • y) = u * starRingEnd ℂ u' * Hf D T x y := by sorry
