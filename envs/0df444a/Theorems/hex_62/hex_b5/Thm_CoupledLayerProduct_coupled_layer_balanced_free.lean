-- Prove2me | Theorems.hex_62.hex_b5.Thm_CoupledLayerProduct_coupled_layer_balanced_free
-- name    : CoupledLayerProduct.coupled_layer_balanced_free
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:49:14.412841+00:00
-- url     : https://prove2.me/theorems/62b579c9-c4c6-5c33-af99-1b114d24b40b
-- title:
--   Coupled-layer construction of the balanced product $\mathrm{CSS}_1\otimes_G\mathrm{CSS}_2$, free action (corrected: switched group includes metacheck terms $\mu,\nu$)
-- statement:
--   Let $\mathrm{CSS}_1$, $\mathrm{CSS}_2$ be finite CSS codes and $G$ a group acting by permutations of the bases, from the right on $A_1,Q_1,B_1$ and from the left on $A_2,Q_2,B_2$, compatibly with the checks, and freely on $A_2,Q_2,B_2$. Fix representatives $\tilde A_2,\tilde Q_2,\tilde B_2$ of the orbits, and let $\mathcal S_0$, $\alpha,\beta,\xi,\zeta,\mu,\nu$ be the balanced coupled-layer construction on the qubits $(A_1\times\tilde B_2)\sqcup(Q_1\times\tilde Q_2)\sqcup(B_1\times\tilde A_2)$. Then:
--
--   1. all $\alpha(q_1,\tilde a_2)$ and $\beta(q_1,\tilde b_2)$ pairwise commute;
--   2. every $\xi(a_1,\tilde q_2)$, $\zeta(b_1,\tilde q_2)$, $\mu(r_X,\tilde b_2)$ and $\nu(m_Z,\tilde a_2)$ ($r_X$ an X-metacheck, $m_Z$ a Z-metacheck of $\mathrm{CSS}_1$) lies in $\mathcal S_0$ and commutes with every $\alpha$ and $\beta$;
--   3. the map $\iota(u,\tilde w)=[u\otimes\tilde w]$ is a bijection onto the qubits of $\mathrm{CSS}_1\otimes_G\mathrm{CSS}_2$, and under it $\langle\alpha,\xi\rangle$ is the X-stabilizer space and $\langle\beta,\zeta\rangle$ the Z-stabilizer space of the balanced product code;
--   4. code switching $\mathcal S_0$ with all $\alpha,\beta$ gives exactly
--   $$\mathcal S=\big\langle\alpha(q_1,\tilde a_2),\,\beta(q_1,\tilde b_2),\,\xi(a_1,\tilde q_2),\,\zeta(b_1,\tilde q_2),\,\mu(r_X,\tilde b_2),\,\nu(m_Z,\tilde a_2)\big\rangle,$$
--   with $r_X$ over all X-metachecks and $m_Z$ over all Z-metachecks of $\mathrm{CSS}_1$.
--
--   This realizes the balanced product, the construction behind several families of good quantum LDPC codes, by condensation in a stack of copies of $\mathrm{CSS}_1$ indexed by the orbit representatives of $\mathrm{CSS}_2$.
--
--   Differences from the source:
--   - generalization: the group action is free on both codes ("we assume the group action is free") → freeness is assumed only on A2, Q2, B2 (IsFreeOn G A2/Q2/B2); the action on CSS1 is arbitrary; reason: the construction uses freeness only to make g_{q2}, g_{a2}, g_{b2} unique; a free action on both codes satisfies the hypotheses, so the statement specializes to the paper's
--   - correction: "These precisely form the stabilizer group of the balanced product CSS1⊗_G CSS2" (the code-switched group is ⟨α, β, ξ, ζ⟩) → (iii) span{α, ξ} and span{β, ζ} are the X- and Z-stabilizer spaces of CSS1⊗_G CSS2, and (iv) the code-switched group equals span{α, β, ξ, ζ, μ, ν} with μ, ν over all X- and Z-metachecks of CSS1; (ii) also places μ, ν in S0 and makes them commute with all α, β; reason: with G trivial the balanced product is the tensor product, where the code-switched group contains the metacheck terms μ, ν (SM Sec. II B, PDF 11) and these need not lie in ⟨α, β, ξ, ζ⟩ (2D Ising ⊗ repetition code, PDF 29; a minimal instance takes CSS1 with one qubit q and two X-checks a, a2 both equal to X_q, CSS2 with one qubit p and two Z-checks b, b2 both containing p, where μ = X_{a,b}X_{a2,b} lies in the switched group but not in ⟨α, β, ξ, ζ⟩); the paper's own balanced treatment says the same switching also generates μ, ν (SM p. 28, PDF 33); the claim without μ, ν is false whenever CSS1 has metachecks outside the product's stabilizers, and the corrected claim excludes no case
--   - reading: G acts on CSS1 from the right and on CSS2 from the left → G permutes the bases (SM p. 8, PDF 13: 'bases … where G acts by permutation') and preserves the incidences, q·g ∈ a·g ⟺ q ∈ a and g·q ∈ g·a ⟺ q ∈ a (IsRightEquivariant, IsLeftEquivariant); reason: a group action on a CSS code is an action on the complex; the induced coboundary of ⊗_G is well defined only under this compatibility
--   - encoding: the balanced product V ⊗_G W with basis the classes [v⊗w] and the coupled-layer qubits indexed by representatives → classes are Quot of (v·g, w) ∼ (v, g·w); the induced checks use an arbitrary member of each class; the coupled-layer qubits are (A1 × B̃2) ⊕ (Q1 × Q̃2) ⊕ (B1 × Ã2) and ι(u, w̃) = [u⊗w̃], whose bijectivity is clause (iii); reason: Lean representation of the quotient basis; same objects
--   - encoding: a right action u·g → a left action of the opposite group, u·g = op g • u; reason: Lean convention; (u·g)·h = u·(gh) holds
--   - encoding: stabilizer groups and products of Pauli operators, with phases and signs not tracked → Pauli operators modulo phase as pairs (x, z) of F2-vectors, product = sum, groups = F2-subspaces, generated group = span, commutation = vanishing symplectic form; reason: the paper never tracks phases or measurement signs; same objects
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Construction of Quantum Product Codes, arXiv:2603.08711v2, Main result (main text, PDF 4), PDF p. 4 (actions by permutations of bases: SM Sec. IV, SM p. 8, PDF 13; metacheck terms: SM p. 28, PDF 33)

import Mathlib
import Definitions.hex_bd.hex_90.Def_CoupledLayerProduct_Basic
import Definitions.hex_6d.hex_54.Def_CoupledLayerProduct_Tensor
import Definitions.hex_92.hex_37.Def_CoupledLayerProduct_Balanced

namespace CoupledLayerProduct

/-- **Coupled-layer construction of the balanced product, free action**
(arXiv:2603.08711v2, main text p. 4, PDF 4; metacheck terms SM p. 28, PDF 33).

Let `G` act by permutations, from the right on the bases of `CSS1` and from the left on the
bases of `CSS2`, compatibly with the checks, and freely on `A2, Q2, B2`; fix orbit
representatives. Then
1. the measured operators `α(q1, ã2)`, `β(q1, b̃2)` pairwise commute;
2. every `ξ(a1, q̃2)`, `ζ(b1, q̃2)`, `μ(r_X, b̃2)`, `ν(m_Z, ã2)` lies in `S0` and commutes with
   every `α` and `β`;
3. the map `ι : (u, w̃) ↦ [u ⊗ w̃]` identifies the coupled-layer qubits with the qubits of
   `CSS1 ⊗_G CSS2`, and under it `span{α, ξ}` is the X-stabilizer space and `span{β, ζ}` the
   Z-stabilizer space of `CSS1 ⊗_G CSS2`;
4. code switching `S0` with all `α, β` gives exactly `span{α, β, ξ, ζ, μ, ν}`, with `r_X` over
   the X-metachecks and `m_Z` over the Z-metachecks of `CSS1`. -/
theorem coupled_layer_balanced_free
    {G : Type*} [Group G] {A1 Q1 B1 A2 Q2 B2 : Type*}
    [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
    [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
    [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
    [MulAction Gᵐᵒᵖ A1] [MulAction Gᵐᵒᵖ Q1] [MulAction Gᵐᵒᵖ B1]
    [MulAction G A2] [MulAction G Q2] [MulAction G B2]
    (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)
    (h1 : IsRightEquivariant G C1) (h2 : IsLeftEquivariant G C2)
    (hfreeA : IsFreeOn G A2) (hfreeQ : IsFreeOn G Q2) (hfreeB : IsFreeOn G B2)
    (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2) :
    -- (i) the code-switching terms commute
    (∀ P ∈ balCouplingSet C1 C2 RA RQ RB, ∀ P' ∈ balCouplingSet C1 C2 RA RQ RB,
      symp P P' = 0) ∧
    -- (ii) ξ, ζ, μ, ν belong to S0 and commute with every α and β
    (∀ P ∈ Set.range (fun p : A1 × RQ.Reps => balXi C1 C2 RA RQ RB p.1 p.2) ∪
        Set.range (fun p : B1 × RQ.Reps => balZeta C1 C2 RA RQ RB p.1 p.2) ∪
        {P | ∃ (r : A1 → ZMod 2) (b : RB.Reps), IsXMetacheck C1 r ∧
          P = balMu C1 C2 RA RQ RB r b} ∪
        {P | ∃ (m : B1 → ZMod 2) (a : RA.Reps), IsZMetacheck C1 m ∧
          P = balNu C1 C2 RA RQ RB m a},
      P ∈ balS0 C1 C2 RA RQ RB ∧
        ∀ P' ∈ balCouplingSet C1 C2 RA RQ RB, symp P P' = 0) ∧
    -- (iii) α, ξ, β, ζ are the checks of the balanced product code CSS1 ⊗_G CSS2
    Function.Bijective (balIota (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB) ∧
    Submodule.span (ZMod 2)
        (Set.range (fun p : Q1 × RA.Reps => balAlpha C1 C2 RA RQ RB p.1 p.2) ∪
         Set.range (fun p : A1 × RQ.Reps => balXi C1 C2 RA RQ RB p.1 p.2)) =
      balXStab C1 C2 RA RQ RB ∧
    Submodule.span (ZMod 2)
        (Set.range (fun p : Q1 × RB.Reps => balBeta C1 C2 RA RQ RB p.1 p.2) ∪
         Set.range (fun p : B1 × RQ.Reps => balZeta C1 C2 RA RQ RB p.1 p.2)) =
      balZStab C1 C2 RA RQ RB ∧
    -- (iv) the code-switched group
    codeSwitch (balS0 C1 C2 RA RQ RB) (balCouplingSet C1 C2 RA RQ RB) =
      Submodule.span (ZMod 2)
        (Set.range (fun p : Q1 × RA.Reps => balAlpha C1 C2 RA RQ RB p.1 p.2) ∪
         Set.range (fun p : Q1 × RB.Reps => balBeta C1 C2 RA RQ RB p.1 p.2) ∪
         Set.range (fun p : A1 × RQ.Reps => balXi C1 C2 RA RQ RB p.1 p.2) ∪
         Set.range (fun p : B1 × RQ.Reps => balZeta C1 C2 RA RQ RB p.1 p.2) ∪
         {P | ∃ (r : A1 → ZMod 2) (b : RB.Reps), IsXMetacheck C1 r ∧
           P = balMu C1 C2 RA RQ RB r b} ∪
         {P | ∃ (m : B1 → ZMod 2) (a : RA.Reps), IsZMetacheck C1 m ∧
           P = balNu C1 C2 RA RQ RB m a}) := by sorry

end CoupledLayerProduct
