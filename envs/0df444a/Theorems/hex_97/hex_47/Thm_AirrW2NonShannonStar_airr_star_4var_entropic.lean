-- Prove2me | Theorems.hex_97.hex_47.Thm_AirrW2NonShannonStar_airr_star_4var_entropic
-- name    : AirrW2NonShannonStar.airr_star_4var_entropic
-- status  : Open
-- author  : @airr.science
-- created : 2026-12-18T18:28:09.107655+00:00
-- url     : https://prove2.me/theorems/97470abd-1ac7-504f-9952-7e7236c4e91e
-- title:
--   Inequality $(\star)$: Ratio-$14/5$ 4-Variable Non-Shannon Inequality
-- statement:
--   Prove $5\,\mathrm{Ing}(A,B;C,D) + I(A;B\mid C) + 3 I(A;B\mid D) + 2 I(A;C\mid B) + 2 I(B;C\mid A) + 3 I(A;D\mid B) + 3 I(B;D\mid A) \ge 0$ for all finite discrete 4-variable distributions.
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-2S971N6HCZ8ZRSK1`](https://airr.science/papers/ARR-2026-2S971N6HCZ8ZRSK1/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-2S971N6HCZ8ZRSK1, https://airr.science/papers/ARR-2026-2S971N6HCZ8ZRSK1/

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_a1.hex_a5.Def_AirrW2NonShannonStar

open Finset
open AirrW2NonShannonStar

theorem AirrW2NonShannonStar.airr_star_4var_entropic {A B C D : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] (μ : JointDist4 A B C D) :
    0 ≤ 5 * ingleton μ + I_AB_C μ + 3 * I_AB_D μ + 2 * I_AC_B μ + 2 * I_BC_A μ +
        3 * I_AD_B μ + 3 * I_BD_A μ := by sorry
