-- Prove2me | Theorems.hex_d4.hex_b9.Thm_LPCA_vertexAttachmentRankFormula
-- name    : LPCA.vertexAttachmentRankFormula
-- status  : Proved
-- author  : @kaiyue
-- created : 2026-12-15T01:03:35.318183+00:00
-- url     : https://prove2.me/theorems/d4b9c1fc-e588-5398-b7e1-b5f6ea02ce66
-- title:
--   Corollary 4.2 (with Definition 4.1) — The coupled attachment rank as a cohomology restriction rank and as the rank invariant of the persistent image
-- statement:
--   Let $k$ be a field, $V$ a finite type with decidable equality, and $\mathrm{rank}:V\hookrightarrow\mathbb N$ an injective labelling (it fixes the vertex order, hence the signs of all Čech and simplicial-cochain differentials). Let $K$ be a finite simplicial complex on $V$ (finite downward-closed face family, `LPCA.Complex`); singletons need not be faces, and let $f$ be monotone on $K$ (`FiltrationMonotone K f`), with sublevel complexes $\Delta^t=K^t_f=\{\sigma\in K: f(\sigma)\le t\}$. Fix a vertex $i\in V$, a degree $q\in\mathbb N$, a face $\sigma\subseteq V\setminus\{i\}$ with $\sigma\in\operatorname{lk}_K(i)$ (in Lean $\sigma$ is a finset of the subtype $\{v\mid v\neq i\}$ and the hypothesis is `σ.map (complementEmbedding i) ∈ (link K {i}).faces`), and reals $s\le t$. Put $b=-\mathbf 1_\sigma\in\mathbb Z^{V\setminus\{i\}}$ (`squarefreeNegativeDegree σ`) and $d=q-|\sigma|-1\in\mathbb Z$.
--
--   Let $S'=k[x_j : j\neq i]$ with maximal homogeneous ideal $\mathfrak m'$. For each $r$, regard $\operatorname{del}_{\Delta^r}(i)$ and $\operatorname{lk}_{\Delta^r}(i)$ as complexes on $V\setminus\{i\}$, and let
--   $$D_r=H^q_{\mathfrak m'}\bigl(k[\operatorname{del}_{\Delta^r}(i)]\bigr)_b,\qquad L_r=H^q_{\mathfrak m'}\bigl(k[\operatorname{lk}_{\Delta^r}(i)]\bigr)_b$$
--   be the degree-$b$ homogeneous pieces of the actual local cohomology modules (Mathlib's Ext-colimit local cohomology; `vertexDeletionPiecePersistence`, `vertexLinkPiecePersistence`, $\mathbb R^{\mathrm{op}}$-indexed). Let $\eta^{t\to s}:D_t\to D_s$ and $\zeta^{t\to s}:L_t\to L_s$ be the maps induced by the face-ring surjections, and $\rho_r:D_r\to L_r$ the map induced by the surjection $k[\operatorname{del}_{\Delta^r}(i)]\twoheadrightarrow k[\operatorname{lk}_{\Delta^r}(i)]$ (the components of the natural transformation `vertexAttachmentPieceTransformation`). Let $\mathbb I$ be the image persistence module of $\rho$ (`vertexAttachmentImagePersistence`): $\mathbb I_r=\rho_r(D_r)\subseteq L_r$, with structure maps $\mathbb I_t\to\mathbb I_s$ the restrictions of $\zeta^{t\to s}$. Finally let
--   $$A^t=\operatorname{del}_{\operatorname{lk}_{\Delta^t}(\sigma)}(i)=\operatorname{lk}_{\Delta^t}(\sigma)\cap\operatorname{del}_{\Delta^t}(i),\qquad B^s=\operatorname{lk}_{\Delta^s}(\sigma\cup\{i\}),$$
--   so that $B^s\subseteq A^t$ (`attachmentCrossAmbientInclusion`), and let $\widetilde H^d(A^t;k)\to\widetilde H^d(B^s;k)$ be the reduced simplicial cohomology restriction (`reducedFaceCohomologyRestriction`; reduced cochains include the empty face in degree $-1$, and the void complex has zero cohomology).
--
--   Define the attachment rank $\chi^{q,s\to t}_{i,\sigma}=\operatorname{rank}\bigl(\zeta^{t\to s}\circ\rho_t : D_t\to L_s\bigr)$, where $\operatorname{rank}$ means $\dim_k$ of the image (`Module.finrank k (LinearMap.range _)`). Then
--   $$\chi^{q,s\to t}_{i,\sigma}=\operatorname{rank}\bigl(\rho_s\circ\eta^{t\to s}\bigr)=\operatorname{rank}\Bigl(\widetilde H^d(A^t;k)\to\widetilde H^d(B^s;k)\Bigr)=\operatorname{rank}\bigl(\mathbb I_t\to\mathbb I_s\bigr).$$
-- source:
--   https://arxiv.org/abs/2609.02858v1, §4.3 (The coupled attachment rank), Definition 4.1 and Corollary 4.2 (Kaiyue He, Faisal Suwayyid, Guo-Wei Wei, Localized Persistent Commutative Algebra)

import Definitions.hex_8d.hex_87.Def_LPCA_Solutions_LPCA_VertexAttachmentImage_Defs
import Definitions.hex_2b.hex_7f.Def_LPCA_Solutions_LPCA_FamilyHochsterPersistence_MinusOne20261025_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open LPCA

open CategoryTheory

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem LPCA.vertexAttachmentRankFormula
    (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (i : V) (q : ℕ) (σ : Finset {v : V // v ≠ i})
    (hσ : σ.map (complementEmbedding i) ∈ (link K {i}).faces)
    (s t : ℝ) (hst : s ≤ t) :
    Module.finrank k (LinearMap.range
        ((vertexAttachmentPieceTransformation k rank K f hf i (squarefreeNegativeDegree σ) q).app
            (OrderDual.toDual t) ≫
          (vertexLinkPiecePersistence k rank K f hf i (squarefreeNegativeDegree σ) q).map
            (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))).hom) =
      Module.finrank k (LinearMap.range
        ((vertexDeletionPiecePersistence k rank K f hf i (squarefreeNegativeDegree σ) q).map
            (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst)) ≫
          (vertexAttachmentPieceTransformation k rank K f hf i (squarefreeNegativeDegree σ) q).app
            (OrderDual.toDual s)).hom) ∧
    Module.finrank k (LinearMap.range
        ((vertexAttachmentPieceTransformation k rank K f hf i (squarefreeNegativeDegree σ) q).app
            (OrderDual.toDual t) ≫
          (vertexLinkPiecePersistence k rank K f hf i (squarefreeNegativeDegree σ) q).map
            (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))).hom) =
      Module.finrank k (LinearMap.range
        (reducedFaceCohomologyRestriction k rank
          (attachmentCrossAmbientInclusion K f hf i σ s t hst)
          ((q : ℤ) - (σ.card : ℤ) - 1)).hom) ∧
    Module.finrank k (LinearMap.range
        ((vertexAttachmentPieceTransformation k rank K f hf i (squarefreeNegativeDegree σ) q).app
            (OrderDual.toDual t) ≫
          (vertexLinkPiecePersistence k rank K f hf i (squarefreeNegativeDegree σ) q).map
            (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))).hom) =
      Module.finrank k (LinearMap.range
        ((vertexAttachmentImagePersistence k rank K f hf i (squarefreeNegativeDegree σ) q).map
          (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))).hom) := by sorry
