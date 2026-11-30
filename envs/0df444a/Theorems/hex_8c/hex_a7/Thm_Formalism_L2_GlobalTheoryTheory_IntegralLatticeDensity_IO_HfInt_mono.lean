-- Prove2me | Theorems.hex_8c.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_HfInt_mono
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.HfInt_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:40:36.072255+00:00
-- url     : https://prove2.me/theorems/8ca71777-e906-49b2-9166-eb7d345d7eb5
-- title:
--   IO: Hf Int mono
-- statement:
--   The IO construction uses the Hf Int mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfGen.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfGen.lean#L74-L76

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.HfInt_mono (T : Tor D) {La₁ La₂ : AddSubgroup (VC D N N')} (hle : La₁ ≤ La₂)
    (h : HfInt T La₂) : HfInt T La₁ := by sorry
