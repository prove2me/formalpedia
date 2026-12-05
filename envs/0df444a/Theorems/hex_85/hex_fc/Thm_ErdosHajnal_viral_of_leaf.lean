-- Prove2me | Theorems.hex_85.hex_fc.Thm_ErdosHajnal_viral_of_leaf
-- name    : ErdosHajnal.viral_of_leaf
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-05T00:58:36.210926+00:00
-- url     : https://prove2.me/theorems/85fc20a5-c601-5d18-9ff9-f71f586df83c
-- title:
--   Virality is preserved by adding a leaf
-- statement:
--   **Virality is preserved by adding a leaf (singleton case).**
--
--   Let $G$ be a finite graph and let $v\in V(G)$ be a vertex of degree one, with unique neighbour $w$. If the induced subgraph $G-v$ is viral (in the sense of `ErdosHajnal.Viral`), then $G$ is viral.
--
--   This is the case $\mathcal F=\{G\}$, $H_1=H_2=G$, $v_1=v_2=v$ of Theorem 7.8 of Nguyen–Scott–Seymour, *Induced subgraph density. IV. New graphs with the Erdős–Hajnal property* (arXiv:2307.06455): if $\mathcal F$ is a finite set of graphs, $H_1,H_2\in\mathcal F$, and for $i=1,2$ the vertex $v_i$ has degree one in $H_i$ and the family $\{H_i\setminus\{v_i\}\}\cup(\mathcal F\setminus\{H_i\})$ is viral, then $\mathcal F$ is viral. A single graph $H$ is viral exactly when the family $\{H\}$ is viral, so the singleton case above is the instance used by the leaf reduction.
--
--   Combined with the Bucić–Fox–Pham equivalence between the Erdős–Hajnal and viral properties, this gives the Erdős–Hajnal form of the leaf reduction (Corollary 1.8 of Huang–Ju–Zhou, arXiv:2606.06258).
--
--   **Formalization Note** The deleted graph $G-v$ is represented as `G.induce ({x : V | x ≠ v} : Set V)`. The hypothesis `hv` says that $v$ has a unique neighbour $w$; in particular its degree is one.
-- source:
--   T. Nguyen, A. Scott, P. Seymour, Induced subgraph density. IV. New graphs with the Erdős–Hajnal property, Transactions of the American Mathematical Society (2026), arXiv:2307.06455, Theorem 7.8 (singleton case), and Theorem 1.7; S. Huang, Y. Ju, Y. Zhou, Erdős–Hajnal conjecture beyond five-vertex graphs, arXiv:2606.06258, Corollary 1.8.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_93.hex_6d.Def_ErdosHajnal_Viral

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem viral_of_leaf {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    (hv : ∃ w : V, G.Adj v w ∧ ∀ u : V, G.Adj v u → u = w) :
    Viral (G.induce ({x : V | x ≠ v} : Set V)) → Viral G := by
  sorry

end ErdosHajnal
