-- Prove2me | Theorems.hex_a7.hex_95.Thm_LPCA_vertexStaticHochster
-- name    : LPCA.vertexStaticHochster
-- status  : Proved
-- author  : @kaiyue
-- created : 2026-12-15T00:56:47.845348+00:00
-- url     : https://prove2.me/theorems/a79518dd-f901-5bd9-b7b8-91297d6f9ab4
-- title:
--   Corollary 2.10 — combinatorial description of vertex-prime local cohomology
-- statement:
--   Let $\Bbbk$ be a field, $V$ a finite vertex set with an injective labelling $\mathrm{rank}:V\hookrightarrow\mathbb N$ (fixing the vertex order, hence Čech signs and simplicial orientations), and $\Delta$ a finite downward-closed face family on $V$ (void complex and ghost vertices allowed). Let $S=\Bbbk[x_v:v\in V]$, $\Bbbk[\Delta]=S/I_\Delta$, fix $i\in V$ and $\mathfrak p_i=(x_j:j\neq i)$. Regard $\operatorname{del}_\Delta(i)=\{\sigma\in\Delta:i\notin\sigma\}$ and $\operatorname{link}_\Delta(i)=\{\sigma\in\Delta:i\notin\sigma,\ \sigma\cup\{i\}\in\Delta\}$ as complexes on $V\setminus\{i\}$, with the induced vertex order. Fix $q\in\mathbb N$ and a multidegree $a=(c;b)$ with $c=a_i\in\mathbb Z$, $b\in\mathbb Z^{V\setminus\{i\}}$, and put $\sigma=\operatorname{supp}_-(b)=\{j\neq i:b_j<0\}$. Let $H^q_{\mathfrak p_i}(\Bbbk[\Delta])_{(c;b)}$ be the multidegree-$(c;b)$ piece of the local cohomology module $H^q_{\mathfrak p_i}(\Bbbk[\Delta])$ (Ext-colimit definition), as a $\Bbbk$-vector space.
--
--   1. If $\operatorname{supp}_+(b)\neq\varnothing$, then $H^q_{\mathfrak p_i}(\Bbbk[\Delta])_{(c;b)}=0$.
--   2. If $\operatorname{supp}_+(b)=\varnothing$, then
--   $$\dim_\Bbbk H^q_{\mathfrak p_i}(\Bbbk[\Delta])_{(c;b)}=\begin{cases}\dim_\Bbbk\widetilde H^{\,q-|\sigma|-1}\bigl(\operatorname{link}_{\operatorname{del}_\Delta(i)}(\sigma);\Bbbk\bigr), & c=0,\ \sigma\in\operatorname{del}_\Delta(i),\\[4pt] \dim_\Bbbk\widetilde H^{\,q-|\sigma|-1}\bigl(\operatorname{link}_{\operatorname{link}_\Delta(i)}(\sigma);\Bbbk\bigr), & c\ge1,\ \sigma\in\operatorname{link}_\Delta(i),\\[4pt] 0, & \text{otherwise}.\end{cases}$$
--   3. $\operatorname{link}_{\operatorname{del}_\Delta(i)}(\sigma)=\operatorname{link}_\Delta(\sigma)\cap\operatorname{del}_\Delta(i)$ and $\operatorname{link}_{\operatorname{link}_\Delta(i)}(\sigma)=\operatorname{link}_\Delta(\sigma\cup\{i\})$, as complexes on $V\setminus\{i\}$.
--
--   Here $\widetilde H^{r}$ is reduced simplicial cohomology, with $\widetilde H^{-1}(\{\varnothing\};\Bbbk)=\Bbbk$ and $r=q-|\sigma|-1\in\mathbb Z$.
-- source:
--   https://arxiv.org/abs/2609.02858v1, §2.4 "The combinatorial (Hochster) dictionary", Corollary 2.10 (Kaiyue He, Faisal Suwayyid, Guo-Wei Wei, Localized Persistent Commutative Algebra)

import Definitions.hex_65.hex_73.Def_LPCA_Solutions_LPCA_HochsterPersistence_Defs
import Definitions.hex_24.hex_44.Def_LPCA_Solutions_LPCA_VertexSupportPieces_MinusOne20261025_Defs
import Definitions.hex_c2.hex_65.Def_LPCA_Solutions_LPCA_VertexSupportPieces_SixTwo20261211_Defs
import Definitions.hex_a3.hex_34.Def_LPCA_Solutions_LPCA_ComplementLinkIdentities_Defs
import Definitions.hex_45.hex_48.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_MinusOne20261025_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open LPCA

open CategoryTheory

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem LPCA.vertexStaticHochster (rank : V ↪ ℕ) (K : Complex V) (i : V) (c : ℤ)
    (b : {v : V // v ≠ i} → ℤ) (q : ℕ) :
    (positiveSupport b ≠ ∅ →
      supportCohomologyPiece k rank K (vertexSupport i) (extendVertexDegree i c b) q = ⊥) ∧
    (positiveSupport b = ∅ →
      Module.finrank k
          (supportCohomologyPiece k rank K (vertexSupport i) (extendVertexDegree i c b) q) =
        if c = 0 ∧ negativeSupport b ∈
            (restrictComplex (deletion K i) (complementEmbedding i)).faces then
          Module.finrank k (reducedFaceCohomology k ((complementEmbedding i).trans rank)
            (link (restrictComplex (deletion K i) (complementEmbedding i)) (negativeSupport b))
            ((q : ℤ) - ((negativeSupport b).card : ℤ) - 1))
        else if 1 ≤ c ∧ negativeSupport b ∈
            (restrictComplex (link K {i}) (complementEmbedding i)).faces then
          Module.finrank k (reducedFaceCohomology k ((complementEmbedding i).trans rank)
            (link (restrictComplex (link K {i}) (complementEmbedding i)) (negativeSupport b))
            ((q : ℤ) - ((negativeSupport b).card : ℤ) - 1))
        else 0) ∧
    link (restrictComplex (deletion K i) (complementEmbedding i)) (negativeSupport b) =
      restrictComplex (deletion (link K ((negativeSupport b).map (complementEmbedding i))) i)
        (complementEmbedding i) ∧
    link (restrictComplex (link K {i}) (complementEmbedding i)) (negativeSupport b) =
      restrictComplex (link K ((negativeSupport b).map (complementEmbedding i) ∪ {i}))
        (complementEmbedding i) := by sorry
