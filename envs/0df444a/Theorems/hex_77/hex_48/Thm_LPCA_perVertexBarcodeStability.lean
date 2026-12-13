-- Prove2me | Theorems.hex_77.hex_48.Thm_LPCA_perVertexBarcodeStability
-- name    : LPCA.perVertexBarcodeStability
-- status  : Proved
-- author  : @kaiyue
-- created : 2026-12-13T21:40:06.51653+00:00
-- url     : https://prove2.me/theorems/77480e42-ef1c-501d-a33c-2eed03ee9055
-- title:
--   Theorem 3.18 — stability of per-vertex local-cohomology barcodes
-- statement:
--   Let $k$ be any field, $V$ a finite vertex set with an injective rank $V\hookrightarrow\mathbb N$, $K$ a finite downward-closed complex on $V$, and $f,g$ real face weights monotone on $K$, with sublevel filtrations $K^t_f=\{F\in K:f(F)\le t\}$ and $K^t_g$. Fix a vertex $i$, a degree $q$ and a multidegree $\alpha\in\mathbb Z^V$, and let
--   $$\mathbb V^q_{i,\alpha}(f)=\bigl(H^q_{\mathfrak p_i}(k[K^t_f])_\alpha\bigr)_{t\in\mathbb R^{\mathrm{op}}},\qquad \mathfrak p_i=(x_j:j\ne i),$$
--   be the persistence module of actual degree-$\alpha$ subspaces of the Ext-colimit local cohomology, with the maps induced by the quotients $k[K^t_f]\to k[K^s_f]$ for $s\le t$; similarly for $g$. If $\mathcal B_f$ and $\mathcal B_g$ are finite lists of nonempty real intervals with natural isomorphisms $\mathbb V^q_{i,\alpha}(f)\cong\bigoplus_{J\in\mathcal B_f}k_J$ and $\mathbb V^q_{i,\alpha}(g)\cong\bigoplus_{J\in\mathcal B_g}k_J$ (the barcodes, which exist and are unique up to permutation by Theorem 3.10), then
--   $$d_b(\mathcal B_f,\mathcal B_g)\le\|f-g\|_\infty:=\max\bigl(\{0\}\cup\{|f(F)-g(F)|:F\in K\}\bigr).$$
--
--   The face-indexed barcodes $\mathcal B^q_{i,\operatorname{del},\sigma}$ and $\mathcal B^q_{i,\operatorname{lk},\sigma}$ of the paper are the cases $\alpha=(0;-\mathbf 1_\sigma)$ and $\alpha=(1;-\mathbf 1_\sigma)$. The bottleneck distance $d_b$ is the one of the bundle LPCA_BottleneckDistance_Defs.
-- source:
--   https://arxiv.org/abs/2609.02858v1, §3.5, Theorem 3.18 (Kaiyue He, Faisal Suwayyid, Guo-Wei Wei, Localized Persistent Commutative Algebra).

import Definitions.hex_19.hex_b0.Def_LPCA_BottleneckDistance_Defs
import Definitions.hex_71.hex_71.Def_LPCA_Solutions_LPCA_InterleavedFiltrations_Defs
import Definitions.hex_d2.hex_24.Def_LPCA_Solutions_LPCA_IntervalRankInvariant_BarcodeUniqueness20261026_Defs
import Definitions.hex_de.hex_c0.Def_LPCA_Solutions_LPCA_GradedSupportRestriction_MinusOne20261025_Defs
import Definitions.hex_fa.hex_d3.Def_LPCA_Solutions_LPCA_VertexComplement_MinusOne20261025_Defs

set_option autoImplicit false

open LPCA

open CategoryTheory

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem LPCA.perVertexBarcodeStability (rank : V ↪ ℕ)
    (K : Complex V) (f g : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (hg : FiltrationMonotone K g)
    (i : V) (q : ℕ) (a : V → ℤ) (js ks : List NonemptyRealInterval)
    (hjs : Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i) a q ≅
      nonemptyRealIntervalSum k js))
    (hks : Nonempty (supportCohomologyPiecePersistence k rank K g hg (vertexSupport i) a q ≅
      nonemptyRealIntervalSum k ks)) :
    intervalListBottleneckDistance js ks ≤ ENNReal.ofReal (filtrationDiscrepancy K f g) := by sorry
