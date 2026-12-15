-- Prove2me | Theorems.hex_c4.hex_1a.Thm_LangtonsAnt_backward_stack
-- name    : LangtonsAnt.backward_stack
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:08.454904+00:00
-- url     : https://prove2.me/theorems/c41a9da9-241e-5259-b544-b62e42e2e355
-- title:
--   Backward crossing of one layer inside a multi-corridor stack
-- statement:
--   Let $P > 0$, $\tau$ be a state, $Bs, Cs$ be lists of outer and inner layers, $A$ be a layer, and $s' \in \mathbb{Z}$. Assume:
--
--   1. `Stacked (Bs ++ A :: Cs)`;
--   2. `CrossBackward A.L P τ A.s s'` (a $P$-step backward crossing on $\tau$ across levels $[A.s, s')$);
--   3. every inner layer $C \in Cs$ satisfies `Safe C.L C.s P τ` and `Transp A.L (A.s - 4) s' C`; and
--   4. every outer layer $B \in Bs$ satisfies `Side B.L B.s A.L.u P τ`.
--
--   Then running $P \cdot A.n$ steps from $\mathrm{stack}_{Bs \mathbin{+\!+} A :: Cs}(\tau)$ updates $A$'s seam from $A.s$ to $s'$, and every intermediate ant position for $t < P \cdot A.n$ satisfies
--
--   $$(\mathrm{run}_t(\mathrm{stack}_{Bs \mathbin{+\!+} A :: Cs}(\tau))).\mathrm{pos} = \mathrm{mvs}_{Bs}\!\left(\mathrm{mvs}_{Cs}((\mathrm{run}_i(\tau)).\mathrm{pos}) + (j + 1) \cdot A.L.u\right)$$
--
--   for some $i < P$ and $j < A.n$. This supplies the backward-crossing inductive step for both the state and visited-cell multi-corridor Insertion Theorems.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.backward_stack` in `LangtonsAnt.StretchMany` (lines 561–588).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean#L561-L588

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
open LangtonsAnt

theorem LangtonsAnt.backward_stack {P : Nat} (hP : 0 < P) {τ : State} {Bs Cs : List Layer} {A : Layer} {s' : Int}
    (hst : Stacked (Bs ++ A :: Cs)) (hc : CrossBackward A.L P τ A.s s')
    (hsC : All (fun C => Safe C.L C.s P τ) Cs) (ht : All (Transp A.L (A.s - 4) s') Cs)
    (hside : All (fun B => Side B.L B.s A.L.u P τ) Bs) :
    run (P * A.n) (stack (Bs ++ A :: Cs) τ) = stack (Bs ++ A.withSeam s' :: Cs) τ ∧
    ∀ t, t < P * A.n → ∃ i j, i < P ∧ j < A.n ∧
      (run t (stack (Bs ++ A :: Cs) τ)).pos = mvs Bs (mvs Cs (run i τ).pos + Cell.nsmul (j + 1) A.L.u) := by sorry
