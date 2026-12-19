-- Prove2me | Theorems.hex_4c.hex_47.Thm_AutobidInapprox_edge_item_approx
-- name    : AutobidInapprox.edge_item_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:01:59.369523+00:00
-- url     : https://prove2.me/theorems/4c479096-552f-51c0-aa39-edd65b0b29d7
-- title:
--   Edge item under $\beta$-approximate equilibria: the edge autobidder wins it outright
-- statement:
--   In the reduction of Section 3, each edge $e$ of the label cover instance gets an **edge autobidder**. It competes for a single **edge item** with the autobidders whose multipliers $m_{e,\sigma}$ encode the edge constraint (Table 4).
--
--   - The edge autobidder values the edge item at $1+\varepsilon$.
--   - Each autobidder $c_\sigma$ ($\sigma\in\Sigma$) values it at $1/M$.
--   - Every other autobidder values it at $0$.
--
--   For exact equilibria this guarantees that the edge autobidder always obtains the edge item. This theorem shows that the guarantee survives the passage to $\beta$-approximate equilibria (Definition 2.5), as asserted in Remark 2.7.
--
--   Let $(\boldsymbol m,\boldsymbol x)$ be a $\beta$-approximate autobidding equilibrium of an instance containing the edge gadget of Tables 4 and 5, where
--   $$\beta(1+\varepsilon)<\varepsilon .$$
--   Then the edge autobidder obtains the entire edge item, and every other autobidder obtains none of it:
--   $$x_{\mathrm{edge},\,\mathrm{edge\ item}}=1,\qquad x_{i,\,\mathrm{edge\ item}}=0\quad(i\ne\mathrm{edge}).$$
--
--   The reason is that the edge autobidder bids at least $1+\varepsilon$, while every other bid is at most $M\cdot\tfrac1M=1$. Hence no other autobidder is within the factor $1-\beta$ of the top bid.
--
--   **Formalization Note** The gadget is the structure `EdgeGadget`, which records the values of Tables 4 and 5 inside an arbitrary instance $I$. The approximate equilibrium is `IsApproxEquilibrium` (plain second-price auctions). No sign condition on $\beta$ is needed.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Table 4 (p. 14) and the edge-autobidder paragraph (p. 14), Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **The edge item under approximate equilibria** (arXiv:2602.09110v1, Table 4, p. 14, and
Remark 2.7). In an instance containing the edge gadget of Tables 4 and 5, let `(m, x)` be a
`β`-approximate autobidding equilibrium (Definition 2.5) with `β(1 + ε) < ε`. Then the
edge autobidder obtains the whole edge item and no other autobidder obtains any fraction of it. -/
theorem edge_item_approx {N S L : Type} [Fintype N] [Fintype S] (I : Instance N S) (ε β : ℝ)
    (edgeB incB : N) (c : L → N) (edgeItem incItem : S)
    (hG : EdgeGadget I ε edgeB incB c edgeItem incItem) (hε : 0 < ε)
    (hβ : β * (1 + ε) < ε) (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    x edgeB edgeItem = 1 ∧ ∀ i, i ≠ edgeB → x i edgeItem = 0 := by
  sorry

end AutobidInapprox
