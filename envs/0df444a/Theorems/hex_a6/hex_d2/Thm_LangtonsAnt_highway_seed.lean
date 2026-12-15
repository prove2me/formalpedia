-- Prove2me | Theorems.hex_a6.hex_d2.Thm_LangtonsAnt_highway_seed
-- name    : LangtonsAnt.highway_seed
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:35.384296+00:00
-- url     : https://prove2.me/theorems/a6d2351e-7ae8-5bfa-b138-efdb56dfc01d
-- title:
--   Highway seed corollary under regional state agreement
-- statement:
--   Let $s, s' : \mathrm{State}$, let $P \in \mathbb{N}$ with $P > 0$, let $v \in \mathbb{Z}^2$, and let $R \subseteq \mathbb{Z}^2$ be a forward-invariant region satisfying $\forall z \in R,\; z + v \in R$. Suppose $s$ carries a period-$P$, drift-$v$ highway certificate on $R$: for every $j < P$, $(\mathrm{run}(j, s)).\mathrm{pos} \in R$; $(\mathrm{run}(P, s)).\mathrm{dir} = s.\mathrm{dir}$; $(\mathrm{run}(P, s)).\mathrm{pos} = s.\mathrm{pos} + v$; and $(\mathrm{run}(P, s)).\mathrm{col}(z + v) = s.\mathrm{col}(z)$ for all $z \in R$. If $s'$ agrees with $s$ on $R$ ($\mathrm{Agree}(R, s, s')$), then $s'$ follows the same periodic highway forever:
--
--   $$\forall n \in \mathbb{N}, \quad (\mathrm{run}(n + P, s')).\mathrm{pos} = (\mathrm{run}(n, s')).\mathrm{pos} + v.$$
--
--   This seed corollary shows that highway certificates are purely local to $R$ and unaffected by arbitrary modifications of cell colors outside $R$.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.HighwayLemma` (lines 202–224).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/HighwayLemma.lean#L202-L224

import Definitions.hex_65.hex_d3.Def_LangtonsAnt_HighwayLemma
open LangtonsAnt

theorem LangtonsAnt.highway_seed (s s' : State) (P : Nat) (v : Cell) (R : Cell → Prop)
    (hP : 0 < P)
    (hR : ∀ z, R z → R (z + v))
    (hpath : ∀ j, j < P → R (run j s).pos)
    (hdir : (run P s).dir = s.dir)
    (hpos : (run P s).pos = s.pos + v)
    (hcol : ∀ z, R z → (run P s).col (z + v) = s.col z)
    (h : Agree R s s') :
    ∀ n, (run (n + P) s').pos = (run n s').pos + v := by sorry
