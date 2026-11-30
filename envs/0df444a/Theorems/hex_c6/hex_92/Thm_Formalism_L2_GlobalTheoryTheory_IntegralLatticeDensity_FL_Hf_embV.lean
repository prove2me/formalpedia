-- Prove2me | Theorems.hex_c6.hex_92.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_Hf_embV
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL.Hf_embV
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:58:04.77869+00:00
-- url     : https://prove2.me/theorems/c692da80-2f28-5ceb-a002-153cfd76695d
-- title:
--   FL: Hf emb V
-- statement:
--   The FL construction uses the Hf emb V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfTrace.lean#L84-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfTrace.lean#L84-L92

import Mathlib
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL.Hf_embV (T : Tor D) (hT : ∀ τ x, T.emb τ x = embT D τ x) {N N' : ℕ}
    (A B : Matrix (Fin N') (Fin N) D.host.E) :
    Hf D T (embV D T A) (embV D T B) =
      D.host.φ₀ ((hYY D A B : D.host.K) : D.host.E) / (area T.abelian₂ : ℂ) := by sorry
