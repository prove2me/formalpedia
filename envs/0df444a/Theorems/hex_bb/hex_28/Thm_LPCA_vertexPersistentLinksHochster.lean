-- Prove2me | Theorems.hex_bb.hex_28.Thm_LPCA_vertexPersistentLinksHochster
-- name    : LPCA.vertexPersistentLinksHochster
-- status  : Proved
-- author  : @kaiyue
-- created : 2026-12-15T01:01:32.723057+00:00
-- url     : https://prove2.me/theorems/bb286126-7d96-5c35-8a03-2cc6a45ab953
-- title:
--   Theorem 3.8 — persistent links–Hochster formula for vertex-prime local cohomology
-- statement:
--   Let $\Bbbk$ be a field, $V$ a finite vertex set with an injective labelling $\mathrm{rank}\colon V\hookrightarrow\mathbb N$ (used only to fix Čech and simplicial signs), $\Delta$ a finite downward-closed family of subsets of $V$ (the void complex, $\{\varnothing\}$ and ghost vertices are allowed), and $f$ a real face weight with $f(\tau)\le f(\sigma)$ whenever $\tau\subseteq\sigma\in\Delta$. Put $\Delta^t=\{\sigma\in\Delta: f(\sigma)\le t\}$. Fix $i\in V$, $q\in\mathbb N$, and write $S'=\Bbbk[x_v:v\ne i]$, $\mathfrak p_i=(x_v:v\neq i)$, $\mathfrak m'$ the irrelevant ideal of $S'$. A multidegree is written $\alpha=(c;b)$ with $c\in\mathbb Z$ the $x_i$-exponent and $b\in\mathbb Z^{V\setminus\{i\}}$; $\operatorname{supp}_\pm(b)$ are the sets of coordinates where $b$ is positive/negative. $\mathbb V^q_{i,\alpha}$ is the $\mathbb R^{\mathrm{op}}$-indexed persistence module $t\mapsto H^q_{\mathfrak p_i}(\Bbbk[\Delta^t])_\alpha$ (the actual degree-$\alpha$ subspace of Mathlib's Ext-colimit local cohomology), with the map from level $t$ to level $s\le t$ induced by the surjection $\Bbbk[\Delta^t]\to\Bbbk[\Delta^s]$. Fix $s\le t$, $c\in\mathbb Z$ and $b\in\mathbb Z^{V\setminus\{i\}}$ with $\operatorname{supp}_+(b)=\varnothing$; put $\sigma=\operatorname{supp}_-(b)$ (viewed in $V$) and $d=q-|\sigma|-1\in\mathbb Z$. Let $\lambda^{q,s\to t}_{i,(c;b)}=\dim_\Bbbk\operatorname{im}\bigl(\mathbb V^q_{i,(c;b)}(t)\to\mathbb V^q_{i,(c;b)}(s)\bigr)$ be the rank of the actual persistence map. Then
--
--   1. if $c=0$: $\lambda^{q,s\to t}_{i,(c;b)}=\operatorname{rank}\bigl(\widetilde H^d(\operatorname{link}_{\Delta^t}(\sigma)\cap\operatorname{del}_{\Delta^t}(i);\Bbbk)\to\widetilde H^d(\operatorname{link}_{\Delta^s}(\sigma)\cap\operatorname{del}_{\Delta^s}(i);\Bbbk)\bigr)$;
--   2. if $c\ge1$: $\lambda^{q,s\to t}_{i,(c;b)}=\operatorname{rank}\bigl(\widetilde H^d(\operatorname{link}_{\Delta^t}(\sigma\cup\{i\});\Bbbk)\to\widetilde H^d(\operatorname{link}_{\Delta^s}(\sigma\cup\{i\});\Bbbk)\bigr)$,
--
--   where the maps are the restrictions in reduced cohomology induced by the inclusions of complexes on $V$. Here $\operatorname{link}_{\Gamma}(\sigma)\cap\operatorname{del}_\Gamma(i)$ is formalised as $\operatorname{del}_{\operatorname{link}_\Gamma(\sigma)}(i)$ (faces of the link not containing $i$), and $\operatorname{link}_\Gamma(\tau)$ is the void complex when $\tau\notin\Gamma$, whose reduced cohomology is $0$ in every degree (reduced cohomology of $\{\varnothing\}$ is $\Bbbk$ in degree $-1$).
--
--   The paper's remarks that $\lambda=0$ for all other $\alpha$ (cf. Proposition 3.6(a)) and the equivalent formulation in reduced homology are not part of this formal statement.
-- source:
--   https://arxiv.org/abs/2609.02858v1, §3.2, §3.3, Theorem 3.8 (Kaiyue He, Faisal Suwayyid, Guo-Wei Wei, Localized Persistent Commutative Algebra)

import Definitions.hex_d0.hex_4b.Def_LPCA_Solutions_LPCA_VertexHochsterPersistence_MinusOne20261025_Defs
import Definitions.hex_04.hex_4f.Def_LPCA_Solutions_LPCA_AmbientHochsterRanks_Defs
import Definitions.hex_2f.hex_05.Def_LPCA_Solutions_LPCA_ComplementLinkIdentities_MinusOne20261025_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open LPCA

open CategoryTheory

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem LPCA.vertexPersistentLinksHochster (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (i : V) (q : ℕ) (s t : ℝ) (hst : s ≤ t) (c : ℤ) (b : {v : V // v ≠ i} → ℤ)
    (hb : positiveSupport b = ∅) :
    (c = 0 →
      Module.finrank k (LinearMap.range
        ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).map
            (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))).hom) =
      Module.finrank k (LinearMap.range
        (reducedFaceCohomologyRestriction k rank
          (deletion_faces_mono (link_faces_mono (level_faces_mono K f hf hst)
            ((negativeSupport b).map (complementEmbedding i))) i)
          ((q : ℤ) - ((negativeSupport b).card : ℤ) - 1)).hom)) ∧
    (1 ≤ c →
      Module.finrank k (LinearMap.range
        ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).map
            (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))).hom) =
      Module.finrank k (LinearMap.range
        (reducedFaceCohomologyRestriction k rank
          (link_faces_mono (level_faces_mono K f hf hst)
            ((negativeSupport b).map (complementEmbedding i) ∪ {i}))
          ((q : ℤ) - ((negativeSupport b).card : ℤ) - 1)).hom)) := by sorry
