-- Prove2me | Theorems.hex_bc.hex_8d.Thm_LangtonsAnt_insertion_highway_high
-- name    : LangtonsAnt.insertion_highway_high
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:50.430422+00:00
-- url     : https://prove2.me/theorems/bc8dcff2-fa22-5d9c-b40c-9e500babead0
-- title:
--   Single-corridor highway insertion for certificates at or above the seam
-- statement:
--   Let $L : \mathrm{Leveling}$, $P > 0$, and $n \in \mathbb{N}$. Suppose $\mathrm{Guarded}(L, P, \sigma, s, \tau, s', m)$ witnesses a guarded single-corridor derivation from $(\sigma, s)$ to $(\tau, s')$ with $m$ crossings, and let $(Q, w, R)$ with $Q > 0$ be a Highway Lemma certificate for $\tau$ ($\forall z \in R,\; z + w \in R$; $\forall j < Q,\; (\mathrm{run}(j, \tau)).\mathrm{pos} \in R$; $(\mathrm{run}(Q, \tau)).\mathrm{dir} = \tau.\mathrm{dir}$; $(\mathrm{run}(Q, \tau)).\mathrm{pos} = \tau.\mathrm{pos} + w$; $\forall z \in R,\; (\mathrm{run}(Q, \tau)).\mathrm{col}(z + w) = \tau.\mathrm{col}(z)$). If the certificate region lies at or above the terminal seam, i.e., $\forall z \in R,\; s' \le L.\mathrm{lev}(z)$, then the $n$-fold stretched state eventually enters the period-$Q$, drift-$w$ highway:
--
--   $$\exists k \in \mathbb{N},\; \forall j \in \mathbb{N}, \quad (\mathrm{run}(k + j + Q, \mathrm{stretchN}(L, s, n, \sigma))).\mathrm{pos} = (\mathrm{run}(k + j, \mathrm{stretchN}(L, s, n, \sigma))).\mathrm{pos} + w.$$
--
--   This is the high-side case of Theorem 3.6(3), complementing `insertion_highway_low` when the highway forms above the seam.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 808–861).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L808-L861

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.insertion_highway_high {L : Leveling} {P : Nat} (hP : 0 < P) (n : Nat) {σ : State} {s : Int}
    {τ : State} {s' : Int} {m : Nat} (h : Guarded L P σ s τ s' m)
    (Q : Nat) (w : Cell) (R : Cell → Prop) (hQ : 0 < Q)
    (hR : ∀ z, R z → R (z + w))
    (hpath : ∀ j, j < Q → R (run j τ).pos)
    (hdir : (run Q τ).dir = τ.dir)
    (hpos : (run Q τ).pos = τ.pos + w)
    (hcol : ∀ z, R z → (run Q τ).col (z + w) = τ.col z)
    (hside : ∀ z, R z → s' ≤ L.lev z) :
    ∃ k, ∀ j, (run (k + j + Q) (stretchN L s n σ)).pos = (run (k + j) (stretchN L s n σ)).pos + w := by sorry
