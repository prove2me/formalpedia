-- Prove2me | Theorems.hex_79.hex_ab.Thm_OAI_Saxl_stripChain_restriction_any
-- name    : OAI.Saxl.stripChain_restriction_any
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T00:35:28.165264+00:00
-- url     : https://prove2.me/theorems/79ab5c66-a25e-4978-b2e3-c4c672206612
-- title:
--   Iterated Pieri restriction along a chain of horizontal strips for arbitrary tableaux
-- statement:
--   Write $[m]=\{0,1,\dots,m-1\}$ and let $S_m$ be the symmetric group on $[m]$. For $m,d\in\mathbb{N}$ let $W_{m,d}$ be the space of functions from words $w:[m]\to[d]$ to $\mathbb{C}$, on which $S_m$ acts by $(g\cdot x)(w)=x(w\circ g)$; thus the indicator $\delta_w$ of a word is sent to $\delta_{w\circ g^{-1}}$. A Young diagram $\lambda$ is a finite set of cells $(i,j)\in\mathbb{N}^2$ ($i$ the row, $j$ the column) that is closed under moving up or to the left; $|\lambda|$ is its number of cells and $\ell(\lambda)$ its number of rows. A tableau of shape $\lambda$ on $[m]$ is a bijection $t:[m]\to\lambda$ (so $|\lambda|=m$). Its row word $r_t:[m]\to[\ell(\lambda)]$ sends $k$ to the row of $t(k)$; its column group $C_t\le S_m$ consists of the permutations $g$ such that $t(g(k))$ and $t(k)$ lie in the same column for every $k$; its polytabloid is $e_t=\sum_{g\in C_t}\operatorname{sgn}(g)\,g\cdot\delta_{r_t}\in W_{m,\ell(\lambda)}$; and its Specht module $S^t\subseteq W_{m,\ell(\lambda)}$ is the $S_m$-invariant subspace spanned by $\{g\cdot e_t: g\in S_m\}$, with the restricted action.
--
--   *Strip chains.* Let $\mathbf b=(b_1,\dots,b_r)$ be a list of natural numbers and $\nu,\mu$ Young diagrams. A *sized strip chain* from $\nu$ to $\mu$ with sizes $\mathbf b$ is a chain $\nu=\mu_0\subseteq\mu_1\subseteq\dots\subseteq\mu_r=\mu$ of Young diagrams such that every $\mu_j/\mu_{j-1}$ is a *horizontal strip*, meaning that $\mu_j\setminus\mu_{j-1}$ contains at most one cell in each column, with $|\mu_j|=|\mu_{j-1}|+b_j$ ($1\le j\le r$). Empty strips ($b_j=0$) are allowed, and for $r=0$ the chain just says $\nu=\mu$.
--
--   Suppose there is a sized strip chain from $\nu$ to $\mu$ with sizes $(b_1,\dots,b_r)$, and let $s:[a]\to\nu$ and $t:[n]\to\mu$ be arbitrary tableaux. Let $\iota:[a]\to[n]$, $\iota(k)=t^{-1}(s(k))$, be the injective map sending a position of $s$ to the position that $t$ assigns to the same cell. Then there are a coloring $c:[n]\to\mathbb{N}$ and a linear map $F:S^t\to S^s$ such that:
--
--   1. $F$ is surjective;
--   2. $c(i)\le r$ for every position $i$;
--   3. $c(i)=0$ if and only if $i$ lies in the image of $\iota$;
--   4. for every $j\in\{1,\dots,r\}$, exactly $b_j$ positions have color $j$;
--   5. $F$ is equivariant for all color-preserving permutations compatible with $\iota$: for all $g$ and $h$ as below,
--
--   $$
--   c\circ g=c\ \text{ and }\ g\circ\iota=\iota\circ h\quad\Longrightarrow\quad F(g\cdot x)=h\cdot F(x)\ \text{ for all }x\in S^t\qquad(g\in S_n,\ h\in S_a).
--   $$
--
--   This is the iterated horizontal-strip Pieri restriction for any choice of tableaux, not only for canonical ones. It is the form needed to place the smaller tableau on an arbitrary block of positions, which feeds the support-transfer theorem for horizontal strips.
--
--   **Formalization Note** The chain is the inductive predicate `SizedStripChain bs ν μ` with inclusion `hs.le`, and $\iota$ is `tableauInclusion s t hs.le`. With $0$-based list indexing `bs[j]` $=b_{j+1}$, so property 4 reads `(Finset.univ.filter (fun i => c i = j+1)).card = bs[j]` for `j < bs.length`. The existence of the tableaux forces $a=|\nu|$ and $n=|\mu|$. The theorem does not assert that the color classes are the cells of the individual strips; only their sizes are specified.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/Saxl/SizedStrips.lean#L118-L206

import Mathlib
import Definitions.hex_01.hex_35.Def_Saxl
import Definitions.hex_f6.hex_4b.Def_OAI_RepresentationTheory_Saxl_Basic
import Definitions.hex_7f.hex_00.Def_OAI_RepresentationTheory_Saxl_Polytabloid
import Definitions.hex_36.hex_a8.Def_OAI_RepresentationTheory_Saxl_SpechtSubmodule
import Definitions.hex_c5.hex_14.Def_OAI_RepresentationTheory_Saxl_SpechtDuality
import Definitions.hex_c4.hex_e4.Def_OAI_RepresentationTheory_Saxl_TableauTransport
import Definitions.hex_57.hex_4b.Def_OAI_RepresentationTheory_Saxl_StaircaseTensor
import Definitions.hex_df.hex_1f.Def_OAI_RepresentationTheory_Saxl_HighProjection
import Definitions.hex_b5.hex_6d.Def_OAI_RepresentationTheory_Saxl_CoordinateSector
import Definitions.hex_e6.hex_04.Def_OAI_RepresentationTheory_Saxl_PositionSplit
import Definitions.hex_1c.hex_54.Def_OAI_RepresentationTheory_Saxl_BandFactorization
import Definitions.hex_93.hex_df.Def_OAI_RepresentationTheory_Saxl_PathAlternation
import Definitions.hex_76.hex_82.Def_OAI_RepresentationTheory_Saxl_BandMatrices
import Definitions.hex_b2.hex_c7.Def_OAI_RepresentationTheory_Saxl_PathContraction
import Definitions.hex_e5.hex_7b.Def_OAI_RepresentationTheory_Saxl_ColumnContraction
import Definitions.hex_c6.hex_51.Def_OAI_RepresentationTheory_Saxl_BandPairing
import Definitions.hex_05.hex_56.Def_OAI_RepresentationTheory_Saxl_CyclicSector
import Definitions.hex_7f.hex_c3.Def_OAI_RepresentationTheory_Saxl_BandSupport
import Definitions.hex_8b.hex_45.Def_OAI_RepresentationTheory_Saxl_ShapeRigidity
import Definitions.hex_3d.hex_b6.Def_OAI_RepresentationTheory_Saxl_SpechtClassification
import Definitions.hex_98.hex_fb.Def_OAI_RepresentationTheory_Saxl_SupportSeparation
import Definitions.hex_41.hex_03.Def_OAI_RepresentationTheory_Saxl_PositionTensor
import Definitions.hex_5b.hex_17.Def_OAI_RepresentationTheory_Saxl_BandOrbit
import Definitions.hex_29.hex_e6.Def_OAI_RepresentationTheory_Saxl_BandGlue
import Definitions.hex_ac.hex_11.Def_OAI_RepresentationTheory_Saxl_SignEquivalence
import Definitions.hex_c0.hex_d2.Def_OAI_RepresentationTheory_Saxl_PieriRestriction
import Definitions.hex_f7.hex_61.Def_OAI_RepresentationTheory_Saxl_StripExtension
import Definitions.hex_4d.hex_95.Def_OAI_RepresentationTheory_Saxl_SizedStrips

open OAI OAI.Saxl
open scoped TensorProduct

theorem OAI.Saxl.stripChain_restriction_any {bs ν μ} (hs : SizedStripChain bs ν μ)
    {a n : ℕ} (s : Tableau a ν) (t : Tableau n μ) :
    ∃ (c : Fin n → ℕ) (F : Specht t →ₗ[ℂ] Specht s),
      Function.Surjective F ∧
      (∀ i, c i ≤ bs.length) ∧
      (∀ i, c i = 0 ↔ i ∈ Set.range (tableauInclusion s t hs.le)) ∧
      (∀ j (hj : j < bs.length), (Finset.univ.filter (fun i => c i = j+1)).card = bs[j]) ∧
      (∀ (g : Equiv.Perm (Fin n)) (h : Equiv.Perm (Fin a)),
        (∀ i, c (g i) = c i) →
        (∀ k, g (tableauInclusion s t hs.le k) =
          tableauInclusion s t hs.le (h k)) →
        ∀ x, F (spechtRep t g x) = spechtRep s h (F x)) := by sorry
