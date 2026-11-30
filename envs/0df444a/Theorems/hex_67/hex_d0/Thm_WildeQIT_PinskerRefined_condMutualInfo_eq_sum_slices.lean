-- Prove2me | Theorems.hex_67.hex_d0.Thm_WildeQIT_PinskerRefined_condMutualInfo_eq_sum_slices
-- name    : WildeQIT.PinskerRefined.condMutualInfo_eq_sum_slices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:55:36.589267+00:00
-- url     : https://prove2.me/theorems/67d0d422-ba0a-43c7-a396-f6bbbdfb627b
-- title:
--   $I(X;Y|Z)=\sum_z p_Z(z)\,I(X;Y|Z=z)$
-- statement:
--   Let $X,Y,Z$ be discrete random variables on finite alphabets with joint distribution $p_{XYZ}$ and $Z$-marginal $p_Z$. There is a family of distributions $r_z=p_{XY|Z=z}$ on $\mathcal X\times\mathcal Y$, one for each $z$, such that
--
--   1. $p_Z(z)\,r_z(x,y)=p_{XYZ}(x,y,z)$ for all $x,y,z$ (so $r_z$ is the conditional distribution of $(X,Y)$ given $Z=z$ whenever $p_Z(z)>0$), and
--   2. the conditional mutual information is the average of the mutual informations of these conditional distributions:
--
--   $$
--   I(X;Y|Z)=\sum_z p_Z(z)\,I(X;Y|Z=z),\qquad I(X;Y|Z=z)=I(r_z).
--   $$
--
--   This decomposition reduces bounds on conditional mutual information to bounds on mutual information applied conditionally on each value of $Z$, as in the proof of Theorem 10.8.3.
--
--   **Formalization Note** Alphabets are finite types; a random variable is represented by its distribution (`FinDist`) and a pair or triple by its joint distribution, with triples on $\mathcal X\times(\mathcal Y\times\mathcal Z)$. Entropies, mutual informations and relative entropies are the published `WildeQIT` definitions, in bits ($\log=\log_2$, $0\log 0=0$). $I(X;Y|Z)$ is `condMutualInfo`, $p_Z(z)$ is `p.margYZ.snd.prob z`, and $I(r_z)$ is `mutualInfo (r z)`. Where $p_Z(z)=0$ the conditional distribution is undefined and $r_z$ may be any distribution; its term has weight $0$.
-- source:
--   Wilde, From Classical to Quantum Shannon Theory, arXiv:1106.1445v8, https://arxiv.org/abs/1106.1445v8, proof of Theorem 10.8.3, p. 314 ("One can write I(X;Y|Z) = sum_z p_Z(z) I(X;Y|Z = z)")

import Definitions.hex_25.hex_87.Def_WildeQIT_condMutualInfo
import Definitions.hex_21.hex_5d.Def_WildeQIT_mutualInfo

namespace WildeQIT.PinskerRefined
open WildeQIT
theorem condMutualInfo_eq_sum_slices {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : FinDist (α × β × γ)) :
    ∃ r : γ → FinDist (α × β),
      (∀ x y z, p.margYZ.snd.prob z * (r z).prob (x, y) = p.prob (x, y, z)) ∧
        condMutualInfo p = ∑ z, p.margYZ.snd.prob z * mutualInfo (r z) := by sorry
end WildeQIT.PinskerRefined
