-- Prove2me | Theorems.hex_56.hex_b7.Thm_ChainMapHierarchy_theorem_III_27
-- name    : ChainMapHierarchy.theorem_III_27
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:38:56.397889+00:00
-- url     : https://prove2.me/theorems/56b7d560-ed71-5bcc-9775-8d33006023a6
-- title:
--   Theorem III.27 — intra-block $V^\varphi_\ell$ is a logical $C^{\ell-1}Z$ gate with action $\varphi^S_*$ up to lower levels
-- statement:
--   Let $C$ be a based chain complex over $\mathbb F_2$ with a logical basis, $\ell=n+1$, and $\varphi$ a $0$-cycle of $[C[\ell]]=[C^\bullet,[\cdots,C_\bullet]]$, all of whose legs are the code $C$. Then $V^\varphi_\ell$ of Eq. (113) preserves the code space. It acts as a diagonal logical gate $|\bar s\rangle\mapsto(-1)^{P(s)}|\bar s\rangle$ whose $C^{\ell-1}Z$ part is the symmetrization $\varphi^S_*$ of the logical tensor (Eq. (114)), up to logical gates from lower levels of the Clifford hierarchy. Precisely, every $\ell$-fold finite difference $D_{u_1}\cdots D_{u_\ell}P$ equals $\varphi^S_*(u_1,\dots,u_\ell)$. This is the exponent of the repeated group commutator $[[[\bar V,\bar X_{u_1}],\dots],\bar X_{u_\ell}]_{\rm grp}$, Eq. (115).
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based", and Appendix B (Eq. (B7)) notes that the $\oplus$ internal hom of Eq. (47) needs it; for unbounded inputs $[C,D]_j$ need not be finite-dimensional, so Corollary III.16 and Theorem III.20 would fail
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - encoding: the action of an operator on the code space (a logical gate) → equality on every logical computational basis state $|\bar s\rangle$ (the uniform superposition over a coset $\sum_\alpha s_\alpha\,\mathrm{xrep}_\alpha+\operatorname{im}d_0$, unnormalized), for every choice of logical basis; reason: these states span the code space; normalization and linear extension change nothing
--   - reading: "whose action is given by $\varphi^S_*$ ... up to logical gates from lower levels of the Clifford hierarchy" → the logical action is a diagonal gate $(-1)^{P}$ whose $\ell$-fold finite differences all equal $\varphi^S_*$; reason: Eq. (115) and Appendix A 4 identify the $C^{\ell-1}Z$ part with the $\ell$-fold repeated commutator; lower-level diagonal gates have phase polynomials of degree $<\ell$, whose $\ell$-fold differences vanish
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Theorem III.27, p. 32 (restated p. 60)

import Mathlib
import Definitions.hex_2e.hex_9e.Def_ChainMapHierarchy_IntraBlock

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Theorem III.27** (Intra-block logical non-Clifford gates), arXiv:2609.02999v1, p. 32
(restated p. 60).

Let `C` be a based chain complex over `𝔽₂` with logical basis `LB`, `ℓ = n + 1`, and `φ` a
`0`-cycle of `[C[ℓ]] = [C^•, [⋯, C_•]]` (all legs the code `C`). Then `V^φ_ℓ` (Eq. (113))
preserves the code space and is a diagonal logical gate `(-1)^{P(s̄)}` whose `C^{ℓ-1}Z` part is the
symmetrization `φ^S_*` of the logical tensor (Eq. (114)), up to logical gates from lower levels of
the Clifford hierarchy: every `ℓ`-fold finite difference of `P` (the exponent of the `ℓ`-fold
repeated group commutator with logical `X̄` operators, Eq. (115)) equals `φ^S_*`. -/
theorem theorem_III_27 (n : ℕ) (C : F2Complex) (hC : C.IsChainComplex) (LB : LogicalBasis C)
    (φ : (iterHom n fun _ => C).ι → ZMod 2) (hφ : φ ∈ (iterHom n fun _ => C).cycles 0) :
    Preserves (vEll n C φ) C.codeSpace ∧
    ∃ P : (Fin LB.k → ZMod 2) → ZMod 2,
      (∀ s, vEll n C φ *ᵥ logState LB s = sgn2 (P s) • logState LB s) ∧
      ∀ (u : Fin (n + 1) → Fin LB.k → ZMod 2) (s : Fin LB.k → ZMod 2),
        iterDiff P u s = symLogForm n C LB φ u := by sorry

end ChainMapHierarchy
