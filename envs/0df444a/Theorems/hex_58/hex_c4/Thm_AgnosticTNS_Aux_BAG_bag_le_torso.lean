-- Prove2me | Theorems.hex_58.hex_c4.Thm_AgnosticTNS_Aux_BAG_bag_le_torso
-- name    : AgnosticTNS.Aux.BAG.bag_le_torso
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:08:01.00741+00:00
-- url     : https://prove2.me/theorems/58c4e661-d93f-5666-a8b1-fd5f32fe33ac
-- title:
--   Bags are bounded by torso size: $|X_t|\le\mathrm{tor}(t)\le$ width
-- statement:
--   This is Remark 6.7. Let $(\mathcal T,\mathcal X)$ be a tree-cut decomposition of a graph $G$ on $[n]$, and let $t$ be a node of $\mathcal T$. The core vertices $X_t$ are never suppressed when forming the 3-centre $\widetilde H_t$ of the torso at $t$, so
--
--   $$
--   |X_t|\ \le\ \mathrm{tor}(t)\ \le\ \max_{s\in V(\mathcal T)}\max\{\mathrm{adh}(s),\mathrm{tor}(s)\}.
--   $$
--
--   In particular, every bag of a tree-cut decomposition of width $k$ has at most $k$ vertices. This bound on bag sizes, together with the adhesion bound, controls the grouped physical dimension $d^k$ and the bond dimension $\chi^k$ of the TTN representation in Theorem 6.14.
--
--   **Formalization Note** `tor` is the least vertex count over all terminal results of the suppression process (`SuppressStep`) started from the torso, and `tcWidth` is the width $\max_t\max\{\mathrm{adh}(t),\mathrm{tor}(t)\}$ of the decomposition.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 6.7, p.49

import Mathlib
import Definitions.hex_4c.hex_9b.Def_AgnosticTNS_Supplement_tcw
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.BAG

theorem bag_le_torso {n : ℕ} (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n) (t : Fin D.N) :
    (D.X t).card ≤ tor G D t ∧ (D.X t).card ≤ tcWidth G D := by sorry

end AgnosticTNS.Aux.BAG
