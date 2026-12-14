-- Prove2me | Theorems.hex_57.hex_30.Thm_ChainMapHierarchy_theorem_V_6
-- name    : ChainMapHierarchy.theorem_V_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:19.771177+00:00
-- url     : https://prove2.me/theorems/5730f654-69b3-5ec7-9e2b-a4f1b860d392
-- title:
--   Theorem V.6 — every cup product is $\smile_\Delta$ for a $0$-cycle $\Delta$ of $[C^\bullet\otimes C^\bullet,C^\bullet]$
-- statement:
--   For every cup product $\smile$ on a based binary chain complex $C$ there is a $0$-cycle $\Delta$ of the chain map complex $[C^\bullet\otimes C^\bullet,C^\bullet]$ such that $\smile=\smile_\Delta$, i.e. $a\smile b=\Delta(a\otimes b)$ for all cochains $a,b$.
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based", and Appendix B (Eq. (B7)) notes that the $\oplus$ internal hom of Eq. (47) needs it; for unbounded inputs $[C,D]_j$ need not be finite-dimensional, so Corollary III.16 and Theorem III.20 would fail
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - reading: "there exists a $\Delta\in[C^\bullet\otimes C^\bullet,C^\bullet]$" → a $0$-cycle $\Delta$; reason: $\smile_\Delta$ is defined in Eq. (251) for $0$-cycles, and the proof shows that $\Delta$ is a $0$-cycle
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Theorem V.6, p. 52

import Mathlib
import Definitions.hex_0c.hex_4f.Def_ChainMapHierarchy_CupProduct

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Theorem V.6** (Universality of cup product parameterization), arXiv:2609.02999v1, p. 52.

For every cup product `⌣` on a based binary chain complex `C` there is a `0`-cycle `Δ` of the chain
map complex `[C^• ⊗ C^•, C^•]` with `⌣ = ⌣_Δ`, i.e. `a ⌣ b = Δ(a ⊗ b)` for all cochains `a, b`. -/
theorem theorem_V_6 (C : F2Complex) (hC : C.IsChainComplex) (P : CupProduct C) :
    ∃ Δ ∈ (ihom (tensor C.dual C.dual) C.dual).cycles 0, ∀ a b, P.mul a b = cupDelta C Δ a b := by sorry

end ChainMapHierarchy
