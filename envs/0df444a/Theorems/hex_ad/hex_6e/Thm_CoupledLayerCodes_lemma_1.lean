-- Prove2me | Theorems.hex_ad.hex_6e.Thm_CoupledLayerCodes_lemma_1
-- name    : CoupledLayerCodes.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:25.434474+00:00
-- url     : https://prove2.me/theorems/ad6e4f49-2b25-56f8-ad06-3ddcea47195d
-- title:
--   Lemma 1 — the pairs $(q,q')$ with $q\sim q'$ correspond to the pairs $(g,q)$, $q\in\mathrm{Supp}(\tilde s)\cap\mathrm{Supp}(\tilde t\cdot g)$
-- statement:
--   **Lemma 1.** Let $G$ act freely from the right on the qubits. Given $\tilde s$ and $\tilde t$ (their finite supports), the pairs $S=\{(q,q')\mid q\in\tilde s,\ q'\in\tilde t,\ q\sim q'\}$ are in bijection with the pairs $P=\{(g,q)\mid q\in\mathrm{Supp}(\tilde s)\cap\mathrm{Supp}(\tilde t\cdot g)\}$, via $(q,q')\mapsto(g,q)$ where $g$ is the unique element with $q=q'\cdot g$.
--
--   Differences from the source:
--   - reading: "q ∈ s̃", "t̃ · g" → q ∈ Supp(s̃), and Supp(t̃ · g) is the image of the support of t̃ under q′ ↦ q′ · g; reason: the paper writes the operator for its support
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Lemma 1, p. 17

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient

namespace CoupledLayerCodes

/-- **Lemma 1** (arXiv:2608.10069v1, Sec. V, p. 17).
Let `G` act freely on the right on the qubits. Given `s̃` and `t̃` (their supports), the pairs
`S = {(q, q') | q ∈ s̃, q' ∈ t̃, q ∼ q'}` are in bijection with the pairs
`P = {(g, q) | q ∈ Supp(s̃) ∩ Supp(t̃ · g)}`, via `(q, q') ↦ (g, q)` with `g` the unique element such
that `q = q' · g`. -/
theorem lemma_1 {G Q : Type*} [Group G] (act : Q → G → Q) (hact : IsRightAction act)
    (hfree : IsFreeRight act) (s t : Finset Q) :
    ∃ Φ : lemma1PairsS act s t ≃ lemma1PairsP act s t,
      ∀ x, x.1.1 = act x.1.2 (Φ x).1.1 ∧ (Φ x).1.2 = x.1.1 := by sorry

end CoupledLayerCodes
