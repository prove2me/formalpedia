-- Prove2me | Theorems.hex_a7.hex_d1.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_HfInt_iff
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.HfInt_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:35:00.655726+00:00
-- url     : https://prove2.me/theorems/a7d18155-76f5-5970-a9cd-d49783a58043
-- title:
--   IO: Hf Int iff
-- statement:
--   The IO construction uses the Hf Int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfGen.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfGen.lean#L31-L32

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.HfInt_iff (T : Tor D) (La' : AddSubgroup (VC D N N')) :
    HfInt T La' ↔ ∀ x ∈ La', ∀ y ∈ La', Good D (Hf D T x y) := by sorry
