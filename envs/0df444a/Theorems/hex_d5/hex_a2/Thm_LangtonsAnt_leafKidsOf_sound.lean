-- Prove2me | Theorems.hex_d5.hex_a2.Thm_LangtonsAnt_leafKidsOf_sound
-- name    : LangtonsAnt.leafKidsOf_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:39.754824+00:00
-- url     : https://prove2.me/theorems/d5a2087c-29fa-5b49-b1a3-e0205e7058b6
-- title:
--   Depth-inductive soundness of child-box expansion from chain lists
-- statement:
--   Let $r, ns \in \mathbb{N}$, $ds : \mathrm{List}\;(\mathrm{SDrift} \times \mathbb{Z})$, $\mathrm{cells} : \mathrm{List}\;\mathrm{Cell}$, $w : \mathrm{Drift}$, $\mathrm{final}, tb \in \mathbb{N}$, $evs : \mathrm{List}\;(\mathbb{N} \times \mathrm{EvQ})$, $CL : \mathrm{ChainL}$, $b : \mathrm{Cell}$, $\mathrm{rest} : \mathrm{List}\;\mathrm{Cell}$, and $\mathrm{kids} : \mathrm{List}\;\mathrm{Box}$. Assume:
--
--   1. $\mathrm{chainLists}\;ds\;\mathrm{cells}\;w\;\mathrm{final}\;evs\;tb = \mathrm{some}\;CL$ and $(\mathrm{run}\;tb\;(\mathrm{ofCells}\;\mathrm{cells})).\mathrm{pos} = b$;
--   2. $\mathrm{leafKidsOf}\;ns\;(\mathrm{specs0}\;0\;ds)\;(b :: \mathrm{rest})\;CL = \mathrm{some}\;\mathrm{kids}$;
--   3. $\forall K \in \mathrm{kids},\; \forall \rho\;t,\; \mathrm{FirstAt}\;(\mathrm{boxAt}\;K\;\rho)\;t \implies \mathrm{Closed}\;r\;(\mathrm{boxAt}\;K\;\rho)\;(t + 1)$.
--
--   Then for every $\nu : \mathbb{N} \to \mathbb{N}$ and list $\zeta : \mathrm{List}\;\mathrm{Cell}$ with $\zeta = (b :: \mathrm{rest}).\mathrm{map}\;(\mathrm{moveBy}\;\nu\;(\mathrm{specs0}\;0\;ds))$ and $\mathrm{ofCells}\;\zeta = \mathrm{memberL}\;\nu\;(\mathrm{specs0}\;0\;ds)\;\mathrm{cells}$,
--
--   $$\forall t,\; \mathrm{FirstAt}\;\zeta\;t \implies \mathrm{Closed}\;(r + 1)\;\zeta\;(t + 1).$$
--
--   This lifts depth-$r$ closure of all generated child boxes to depth-$(r+1)$ closure of every member of a guarded multi-stretch leaf family.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Kids` (lines 360–448).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Kids.lean#L360-L448

import Definitions.hex_86.hex_06.Def_LangtonsAnt_Kids
open LangtonsAnt

theorem LangtonsAnt.leafKidsOf_sound {r ns : Nat} {ds : List (SDrift × Int)} {cells : List Cell} {w : Drift}
    {final : Nat} {evs : List (Nat × EvQ)} {tb : Nat} {CL : ChainL} {b : Cell} {rest : List Cell}
    {kids : List Box}
    (hCL : chainLists ds cells w final evs tb = some CL)
    (hb : (run tb (ofCells cells)).pos = b)
    (hk : leafKidsOf ns (specs0 0 ds) (b :: rest) CL = some kids)
    (hkids : ∀ K, K ∈ kids → ∀ ρ t, FirstAt (boxAt K ρ) t → Closed r (boxAt K ρ) (t + 1))
    (ν : Nat → Nat) (ζ : List Cell) (hζ : ζ = (b :: rest).map (moveBy ν (specs0 0 ds)))
    (hstate : ofCells ζ = memberL ν (specs0 0 ds) cells) :
    ∀ t, FirstAt ζ t → Closed (r + 1) ζ (t + 1) := by sorry
