-- Prove2me | Theorems.hex_63.hex_30.Thm_ChainMapHierarchy_lemma_III_11
-- name    : ChainMapHierarchy.lemma_III_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:28:40.266828+00:00
-- url     : https://prove2.me/theorems/6330aa73-8bec-5346-98c7-61dd0a993fdd
-- title:
--   Lemma III.11 — chain maps are homotopic iff they induce the same maps on all (co)homology
-- statement:
--   Let $C,D$ be based chain complexes over $\mathbb F_2$ and $\varphi,\psi:C^\bullet\to D_\bullet$ chain maps ($0$-cycles of $[C^\bullet,D_\bullet]$). Then $\varphi$ and $\psi$ are chain homotopic, i.e. $\varphi-\psi=\partial Q+Qd$ is a $0$-boundary of $[C^\bullet,D_\bullet]$, if and only if they induce the same maps $H^i(C)\to H_{-i}(D)$ for every $i$: for every $i$-cocycle $c$, $\varphi(c)-\psi(c)$ is a boundary. In particular, a chain map whose induced maps are all trivial is null-homotopic.
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based", and Appendix B (Eq. (B7)) notes that the $\oplus$ internal hom of Eq. (47) needs it; for unbounded inputs $[C,D]_j$ need not be finite-dimensional, so Corollary III.16 and Theorem III.20 would fail
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - encoding: equality of the induced maps $(\varphi_*)_i=(\psi_*)_i$ on (co)homology → $\varphi(c)-\psi(c)$ is a $(-i)$-boundary for every $i$-cocycle $c$; reason: this is equality of the maps on classes
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Lemma III.11, p. 16

import Mathlib
import Definitions.hex_2e.hex_9b.Def_ChainMapHierarchy_ChainMapComplex

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Lemma III.11** (Trivial chain maps as null homotopies), arXiv:2609.02999v1, p. 16.

For based chain complexes `C`, `D` over `𝔽₂` and chain maps `φ, ψ : C^• → D_•` (`0`-cycles of
`[C^•, D_•]`): `φ` and `ψ` are chain homotopic (`φ - ψ = ∂Q + Qd`, a `0`-boundary of `[C^•, D_•]`)
if and only if they induce the same maps `H^i(C) → H_{-i}(D)` for every `i` (for every `i`-cocycle
`c`, `φ(c) - ψ(c)` is a boundary). Consequently a chain map with trivial action on all
(co)homology is null-homotopic. -/
theorem lemma_III_11 (C D : F2Complex) (hC : C.IsChainComplex) (hD : D.IsChainComplex)
    (φ ψ : (chainMapComplex C D).ι → ZMod 2)
    (hφ : φ ∈ (chainMapComplex C D).cycles 0) (hψ : ψ ∈ (chainMapComplex C D).cycles 0) :
    (φ - ψ ∈ (chainMapComplex C D).boundaries 0 ↔
      ∀ i : ℤ, ∀ c ∈ C.cocycles i, applyMap φ c - applyMap ψ c ∈ D.boundaries (-i)) ∧
    ((∀ i : ℤ, ∀ c ∈ C.cocycles i, applyMap φ c ∈ D.boundaries (-i)) →
      φ ∈ (chainMapComplex C D).boundaries 0) := by sorry

end ChainMapHierarchy
