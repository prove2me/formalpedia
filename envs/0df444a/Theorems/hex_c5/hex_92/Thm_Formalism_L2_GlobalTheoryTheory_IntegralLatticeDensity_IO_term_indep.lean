-- Prove2me | Theorems.hex_c5.hex_92.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_term_indep
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.term_indep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:48:40.847415+00:00
-- url     : https://prove2.me/theorems/c5924e82-3dbb-55da-8d4e-b1ec2a6f58a4
-- title:
--   IO: term indep
-- statement:
--   The IO construction uses the term indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PIopIso.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PIopIso.lean#L73-L83

import Mathlib
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_27.hex_82.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SquareEqDiagOfQuadraticEven
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Classical
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.term_indep (T : Tor D) {La₁ La₂ : AddSubgroup (VC D N N')} (hS : SemiChar T La₂)
    {G : VC D N N' → ℂ} (hG : G ∈ ThSp D T La₁) (a b : La₂)
    (hab : (a : La₂ ⧸ La₁.addSubgroupOf La₂) = (b : La₂ ⧸ La₁.addSubgroupOf La₂))
    (z : VC D N N') :
    al D T (b : VC D N N') * U D T (b : VC D N N') G z =
      al D T (a : VC D N N') * U D T (a : VC D N N') G z := by sorry
