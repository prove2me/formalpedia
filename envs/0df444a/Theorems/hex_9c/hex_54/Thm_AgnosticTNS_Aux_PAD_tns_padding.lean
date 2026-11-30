-- Prove2me | Theorems.hex_9c.hex_54.Thm_AgnosticTNS_Aux_PAD_tns_padding
-- name    : AgnosticTNS.Aux.PAD.tns_padding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:56:18.036731+00:00
-- url     : https://prove2.me/theorems/9c5413d3-4698-5fc3-ba7f-b3a315c0c42b
-- title:
--   Padding virtual indices: $S_d(G,w)\subseteq S_d(G,w')$ for $w\le w'$, and $S_d(G,w)\subseteq S_d(G,\chi)$ for $w\le\chi$
-- statement:
--   Padding a virtual index does not change the represented state. This fact is used whenever bond dimensions are enlarged, e.g. "Grouping and padding preserve the represented state" in the proof of Theorem 6.18, and the reading of $S_d(G,\chi)$ as a union over $w\le\chi$ in Definition 2.1.
--
--   Let $G=([n],E)$ be a graph and let $S_d(G,w)$ be the set of normalised $n$-qudit states admitting a tensor network representation (2.2) on $G$ with bond dimensions $w:E\to\mathbb N$. Let $S_d(G,\chi)=\bigcup_{w:E\to[\chi]}S_d(G,w)$. Then:
--
--   1. if $w(e)\le w'(e)$ for every edge $e$, then $S_d(G,w)\subseteq S_d(G,w')$;
--   2. if $w(e)\le\chi$ for every edge $e$, then $S_d(G,w)\subseteq S_d(G,\chi)$, with no lower bound on $w$ required;
--   3. if $\chi\le\chi'$, then $S_d(G,\chi)\subseteq S_d(G,\chi')$.
--
--   Item 1 extends each local tensor by zero on the new virtual index values. In item 2, a weight $w(e)=0$ makes the contraction empty, so $S_d(G,w)=\emptyset$.
--
--   **Formalization Note** $S_d(G,w)$ and $S_d(G,\chi)$ are the platform definitions `AgnosticTNS.TNS` and `AgnosticTNS.TNSchi`; the contraction is `AgnosticTNS.tnState`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Definition 2.1, Eqs. (2.2)-(2.3), p.12; proof of Theorem 6.18 ('Grouping and padding preserve the represented state'), p.57; Remark 6.9, p.50

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
open AgnosticTNS

namespace AgnosticTNS.Aux.PAD

theorem tns_padding {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) (w w' : G.edgeSet → ℕ) (χ χ' : ℕ) :
    ((∀ e, w e ≤ w' e) → TNS d G w ⊆ TNS d G w') ∧
    ((∀ e, w e ≤ χ) → TNS d G w ⊆ TNSchi d G χ) ∧
    (χ ≤ χ' → TNSchi d G χ ⊆ TNSchi d G χ') := by sorry

end AgnosticTNS.Aux.PAD
