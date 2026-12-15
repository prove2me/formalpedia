-- Prove2me | Theorems.hex_63.hex_f9.Thm_LPCA_vertexChainSplitting
-- name    : LPCA.vertexChainSplitting
-- status  : Proved
-- author  : @kaiyue
-- created : 2026-12-15T00:54:22.59466+00:00
-- url     : https://prove2.me/theorems/63f95b12-5acd-5ff2-9297-79194e9e410f
-- title:
--   Lemma 2.3 — chain-level splitting of the vertex-prime Čech complex
-- statement:
--   Let $\Bbbk$ be a field, $V$ a finite vertex set with an injective labelling $\mathrm{rank}:V\hookrightarrow\mathbb N$ (it fixes the vertex order and hence all Čech signs), and $\Delta$ a finite downward-closed face family on $V$ (`LPCA.Complex`; the void complex and ghost vertices are allowed). Let $S=\Bbbk[x_v:v\in V]$, $\Bbbk[\Delta]=S/I_\Delta$, fix $i\in V$, and put $T=V\setminus\{i\}$, $\mathfrak p_i=(x_j:j\in T)$, $S'=\Bbbk[x_j:j\neq i]$, $\mathfrak m'=(x_j:j\neq i)\subseteq S'$. The deletion $\operatorname{del}_\Delta(i)=\{\sigma\in\Delta:i\notin\sigma\}$ and the link $\operatorname{link}_\Delta(i)=\{\sigma\in\Delta:i\notin\sigma,\ \sigma\cup\{i\}\in\Delta\}$ are regarded as complexes on the vertex set $V\setminus\{i\}$ (Stanley–Reisner rings over $S'$). Multidegrees are written $a=(c;b)$ with $c=a_i\in\mathbb Z$ and $b\in\mathbb Z^{V\setminus\{i\}}$.
--
--   Let $\check C^\bullet_T(\Bbbk[\Delta])$ be the Čech complex of $\Bbbk[\Delta]$ on $x_j$, $j\in T$, regarded as a cochain complex of $\Bbbk$-vector spaces, and $\check C^\bullet_T(\Bbbk[\Delta])_a$ its multidegree-$a$ subcomplex, whose degree-$p$ term is $\prod_{F\subseteq T,\,|F|=p}(\Bbbk[\Delta]_{x_F})_a$ built from the actual homogeneous subspaces of the localizations. Similarly $\check C^\bullet_{\mathfrak m'}(-)_b$ denotes the multidegree-$b$ Čech subcomplex over $S'$ on all variables $x_j$, $j\neq i$, with the induced vertex order on $V\setminus\{i\}$. Then:
--
--   1. $\check C^\bullet_T(\Bbbk[\Delta])$ is the coproduct (direct sum) of its homogeneous subcomplexes, $\check C^\bullet_T(\Bbbk[\Delta])=\bigoplus_{a\in\mathbb Z^V}\check C^\bullet_T(\Bbbk[\Delta])_a$, the structure maps being the actual degree inclusions. (Grouping by $c=a_i$, which is not separately formalized, then gives the paper's form $\check C^\bullet_T(\Bbbk[\Delta])=\bigoplus_{c\in\mathbb Z}\check C^\bullet_T(\Bbbk[\Delta])^{(c)}$ with $\check C^{(c)}=\bigoplus_b\check C_{(c;b)}$.)
--   2. For every $b$ there are isomorphisms of cochain complexes of $\Bbbk$-vector spaces
--   $$\check C^\bullet_T(\Bbbk[\Delta])_{(c;b)}\;\cong\;\begin{cases}\check C^\bullet_{\mathfrak m'}\bigl(\Bbbk[\operatorname{del}_\Delta(i)]\bigr)_b, & c=0,\\[2pt] \check C^\bullet_{\mathfrak m'}\bigl(\Bbbk[\operatorname{link}_\Delta(i)]\bigr)_b, & c\ge 1,\end{cases}$$
--   and $\check C^\bullet_T(\Bbbk[\Delta])_{(c;b)}=0$ for $c\le -1$.
--
--   Item 2 for $c\ge1$ is the multidegreewise form of $\check C^{(c)}\cong x_i^{\,c}\cdot\check C^\bullet_{\mathfrak m'}(\Bbbk[\operatorname{link}_\Delta(i)])$: the piece in degree $(c;b)$ is the link piece in degree $b$, independently of $c\ge1$.
-- source:
--   https://arxiv.org/abs/2609.02858v1, §2.2 "The splitting along a vertex", Lemma 2.3 (Kaiyue He, Faisal Suwayyid, Guo-Wei Wei, Localized Persistent Commutative Algebra)

import Definitions.hex_ae.hex_a7.Def_LPCA_Solutions_LPCA_VertexComplement_SixTwo20261211_Defs
import Definitions.hex_9e.hex_3c.Def_LPCA_Solutions_LPCA_CechGradingColimit_Defs
import Definitions.hex_45.hex_48.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_MinusOne20261025_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open LPCA

open CategoryTheory

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem LPCA.vertexChainSplitting (rank : V ↪ ℕ) (K : Complex V) (i : V) :
    Nonempty (Limits.IsColimit (cechDegreeCocone k rank K (vertexSupport i))) ∧
    ∀ (c : ℤ) (b : {v : V // v ≠ i} → ℤ),
      (c = 0 →
        Nonempty (localizedCechComplex k rank K (vertexSupport i) (extendVertexDegree i c b) ≅
          localizedCechComplex k ((complementEmbedding i).trans rank)
            (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b)) ∧
      (1 ≤ c →
        Nonempty (localizedCechComplex k rank K (vertexSupport i) (extendVertexDegree i c b) ≅
          localizedCechComplex k ((complementEmbedding i).trans rank)
            (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b)) ∧
      (c ≤ -1 →
        Limits.IsZero
          (localizedCechComplex k rank K (vertexSupport i) (extendVertexDegree i c b))) := by sorry
