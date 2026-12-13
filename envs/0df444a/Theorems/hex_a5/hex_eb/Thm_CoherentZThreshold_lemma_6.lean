-- Prove2me | Theorems.hex_a5.hex_eb.Thm_CoherentZThreshold_lemma_6
-- name    : CoherentZThreshold.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:01.144415+00:00
-- url     : https://prove2.me/theorems/a5ebd1bd-d44f-57df-bd88-311290938dc4
-- title:
--   Lemma 6: $c$ has zero syndrome iff each connected component of $\mathrm{supp}(c)$ does
-- statement:
--   For a CSS code and any $\mathbf c\in\mathbb F_2^n$, $\mathbf cH_X^\top=0$ if and only if $\mathbf 1_\gamma H_X^\top=0$ for every connected component $\gamma$ of $\mathrm{supp}(\mathbf c)$ in $\mathcal G_X$.
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - encoding: the connected components $\gamma_1,\dots,\gamma_M$ of $\mathrm{supp}(\mathbf c)$ → every $\gamma$ with `IsComponent C.HX (supp c) γ`: nonempty, connected inside itself, contained in $\mathrm{supp}(\mathbf c)$ and closed under adjacency within it; reason: these are exactly the equivalence classes of (113) on $\mathrm{supp}(\mathbf c)$
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Lemma 6, p. 13

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Lemma 6** (p. 13). For any binary vector `c ∈ 𝔽₂ⁿ`, `c` is a zero-syndrome vector
(`cH_Xᵀ = 0`) if and only if `1_γ` is a zero-syndrome vector for every connected component `γ` of
`supp(c)` in `G_X`. -/
theorem lemma_6 {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (c : F2Vec n) :
    C.HX *ᵥ c = 0 ↔ ∀ γ : Finset (Fin n), IsComponent C.HX (supp c) γ → C.HX *ᵥ indicator γ = 0 := by sorry

end CoherentZThreshold
