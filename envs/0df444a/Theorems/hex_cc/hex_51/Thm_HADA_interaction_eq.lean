-- Prove2me | Theorems.hex_cc.hex_51.Thm_HADA_interaction_eq
-- name    : HADA.interaction_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:44:43.813858+00:00
-- url     : https://prove2.me/theorems/cc519449-2d35-5a07-aba6-1233df3b1bfb
-- title:
--   The mechanism realizes the interactive process
-- statement:
--   If the process run with the analyst's query source answers all $k$ queries, then the $k$-round interaction of the analyst with the mechanism (which replays the history at every round) equals the public transcript of that run.
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Algorithm 1, p.13

import Mathlib
import Definitions.hex_bd.hex_8a.Def_HADA_Defs

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

/-- **The mechanism realizes the process.** If the process run with the analyst's query source
answers all `k` queries, the interaction of the analyst with the mechanism is the public transcript
of that run. -/
theorem interaction_eq {X : Type} (prm : Prm) (A : Analyst X) (s : Fin (∑ j, prm.n j) → X)
    (ω : Seed prm)
    (h : (fold (trans prm (blocksOf prm s) (QA prm.γ A) ω)).ans.length = prm.k) :
    interaction (mech prm ω) A s prm.k =
      pubT prm.γ A (fold (trans prm (blocksOf prm s) (QA prm.γ A) ω)).ans := by sorry

end HADA
