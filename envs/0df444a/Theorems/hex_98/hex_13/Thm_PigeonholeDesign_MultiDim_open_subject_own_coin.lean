-- Prove2me | Theorems.hex_98.hex_13.Thm_PigeonholeDesign_MultiDim_open_subject_own_coin
-- name    : PigeonholeDesign.MultiDim.open_subject_own_coin
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:58:06.799464+00:00
-- url     : https://prove2.me/theorems/98137288-1f89-5bc5-b1c8-12b7ac5358d9
-- title:
--   Before $\tau$, a subject preceded by an even number of same-pigeonhole subjects takes its own coin
-- statement:
--   Consider a pigeonhole design (Definition 3) with an even number $T\ge2$ of subjects, any partition into pigeonholes, any arrival sequence and any coin vector. Let $\tau$ be the first time at which one of the two groups holds $T/2$ subjects (p. ec21). Let $t$ be a subject that arrives before $\tau$ and is preceded by an even number of subjects from its own pigeonhole. Then $t$ is assigned by its own fair coin:
--   $$t<\tau\ \text{ and }\ \#\{s<t:\ s\text{ in the pigeonhole of }t\}\ \text{even}\quad\Longrightarrow\quad w_t=\mathrm{coin}_t .$$
--
--   Before $\tau$ Step 1 of the design never fires. Within a pigeonhole the assignments alternate, so whenever the pigeonhole holds an even number of earlier subjects its control and treated counts are tied and the coin decides. In particular, the single unmatched subject of a pigeonhole at time $\tau$ (the last of an odd number of subjects) carries its own coin. This is the precise form of the statement on p. ec22 that "the assignment of this unmatched subject is control with probability 1/2", and it holds simultaneously for all runs, with no conditioning.
-- source:
--   Zhao and Zhou, Pigeonhole Design, arXiv:2201.12936v6, Definition 3 (p. 16) and proof of Theorem 9 (pp. ec21–ec22: "So far until subject τ, we have not entered the balancing periods"; "the assignment of this unmatched subject is control with probability 1/2")

import Mathlib
import Definitions.hex_8e.hex_b1.Def_PigeonholeDesign_MultiDim_Setting
import Definitions.hex_61.hex_02.Def_PigeonholeDesign_MultiDim_Stopping

namespace PigeonholeDesign.MultiDim

theorem open_subject_own_coin {E ι : Type*} [DecidableEq ι] (T : ℕ) (hT : 2 ≤ T) (hole : E → ι)
    (x : Fin T → E) (coin : Fin T → Bool) (t : Fin T)
    (ht : (t : ℕ) < tau (PigeonholeDesign.Lower.assign hole x coin))
    (he : Even (Finset.univ.filter (fun s : Fin T => s < t ∧ hole (x s) = hole (x t))).card) :
    PigeonholeDesign.Lower.assign hole x coin t = coin t := by sorry

end PigeonholeDesign.MultiDim
