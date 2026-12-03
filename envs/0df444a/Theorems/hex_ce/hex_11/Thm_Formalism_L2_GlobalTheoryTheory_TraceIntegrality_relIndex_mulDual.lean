-- Prove2me | Theorems.hex_ce.hex_11.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_relIndex_mulDual
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.relIndex_mulDual
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:54:17.59495+00:00
-- url     : https://prove2.me/theorems/ce114f4e-41c8-5ece-aeb5-bb927fa8a331
-- title:
--   Trace Integrality: rel Index mul Dual
-- statement:
--   The Trace Integrality construction uses the rel Index mul Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsDual.lean#L60-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsDual.lean#L60-L100

import Definitions.hex_7e.hex_82.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsCount
import Definitions.hex_86.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsDual
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.relIndex_mulDual (S : HSpace E) (L : Submodule (𝓞 E) S.V) [hL : Submodule.IsLattice E L]
    (q : ℕ) (hq : LatT S q L) (hq0 : q ≠ 0) (M : ℕ) :
    (mulDual S M L).relIndex (dualSub S L) = M ^ (Module.finrank ℚ E * S.rank) := by sorry
