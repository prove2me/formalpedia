-- Prove2me | Theorems.hex_64.hex_1c.Thm_LangtonsAnt_forward_stack
-- name    : LangtonsAnt.forward_stack
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:05.607818+00:00
-- url     : https://prove2.me/theorems/641c2fa3-b836-5cef-9759-6112dd9e10a8
-- title:
--   Forward crossing of one layer inside a multi-corridor stack
-- statement:
--   Let $P > 0$, $\tau$ be a state, $Bs, Cs$ be lists of outer and inner layers, $A$ be a layer, and $s' \in \mathbb{Z}$. Assume:
--
--   1. `Stacked (Bs ++ A :: Cs)`;
--   2. `CrossForward A.L P τ s' A.s` (a $P$-step forward crossing on $\tau$ across levels $[s', A.s)$);
--   3. every inner layer $C \in Cs$ satisfies `Safe C.L C.s P τ` and `Transp A.L (s' - 4) A.s C`; and
--   4. every outer layer $B \in Bs$ satisfies `Side B.L B.s A.L.u P τ`.
--
--   Then running $P \cdot A.n$ steps from $\mathrm{stack}_{Bs \mathbin{+\!+} A :: Cs}(\tau)$ updates $A$'s seam from $A.s$ to $s'$, and every intermediate ant position for $t < P \cdot A.n$ has the form
--
--   $$(\mathrm{run}_t(\mathrm{stack}_{Bs \mathbin{+\!+} A :: Cs}(\tau))).\mathrm{pos} = \mathrm{mvs}_{Bs}\!\left(\mathrm{mvs}_{Cs}((\mathrm{run}_i(\tau)).\mathrm{pos}) + j \cdot A.L.u\right)$$
--
--   for some $i < P$ and $j < A.n$. This supplies the forward-crossing inductive step for both the state and visited-cell multi-corridor Insertion Theorems.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.forward_stack` in `LangtonsAnt.StretchMany` (lines 531–559).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean#L531-L559

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
open LangtonsAnt

theorem LangtonsAnt.forward_stack {P : Nat} (hP : 0 < P) {τ : State} {Bs Cs : List Layer} {A : Layer} {s' : Int}
    (hst : Stacked (Bs ++ A :: Cs)) (hc : CrossForward A.L P τ s' A.s)
    (hsC : All (fun C => Safe C.L C.s P τ) Cs) (ht : All (Transp A.L (s' - 4) A.s) Cs)
    (hside : All (fun B => Side B.L B.s A.L.u P τ) Bs) :
    run (P * A.n) (stack (Bs ++ A :: Cs) τ) = stack (Bs ++ A.withSeam s' :: Cs) τ ∧
    ∀ t, t < P * A.n → ∃ i j, i < P ∧ j < A.n ∧
      (run t (stack (Bs ++ A :: Cs) τ)).pos = mvs Bs (mvs Cs (run i τ).pos + Cell.nsmul j A.L.u) := by sorry
