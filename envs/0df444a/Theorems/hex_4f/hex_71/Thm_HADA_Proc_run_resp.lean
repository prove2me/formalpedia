-- Prove2me | Theorems.hex_4f.hex_71.Thm_HADA_Proc_run_resp
-- name    : HADA.Proc.run_resp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:44:43.320262+00:00
-- url     : https://prove2.me/theorems/4f7186c1-009d-5415-9bfb-d750c1cb60b5
-- title:
--   Each step of a run is a response of the acting component
-- statement:
--   In the history produced by a run, the response recorded at step $i$ is the response function of the acting component applied to the first $i$ entries of the history and to that component's noise vector.
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Algorithms 1–2, pp.13–14

import Mathlib
import Definitions.hex_bd.hex_8a.Def_HADA_Defs

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

/-- Every step of a run is answered by the acting component's response function. -/
theorem Proc.run_resp {C : Type} {M : ℕ} (P : Proc C M) (ω : C → Fin M → ℤ) (F : ℕ) (i : ℕ)
    (hi : i < (P.run ω F).length) :
    ((P.run ω F)[i]'hi).2 =
      P.resp ((P.run ω F)[i]'hi).1 ((P.run ω F).take i) (ω ((P.run ω F)[i]'hi).1) := by sorry

end HADA
