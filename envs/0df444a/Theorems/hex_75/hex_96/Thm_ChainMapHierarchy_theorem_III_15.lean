-- Prove2me | Theorems.hex_75.hex_96.Thm_ChainMapHierarchy_theorem_III_15
-- name    : ChainMapHierarchy.theorem_III_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:42:15.016299+00:00
-- url     : https://prove2.me/theorems/7596513a-7316-566a-8e76-25f00f2f79bd
-- title:
--   Theorem III.15 — the homology of $[C^\bullet,D_\bullet]$ labels logical CZ gates and logical $Z$ measurements, exhaustively (corrected: exhaustive measurement needs $\dim H^{-1}(C)$ large enough)
-- statement:
--   Let $C,D$ be based chain complexes over $\mathbb F_2$ with logical bases, $\{[c_i]\}$ a basis of $H^{-1}(C)$, and $\psi_{\rm anc}$ any hypergraph cluster state of $C$.
--   1. For every $0$-cycle $\varphi$ of $[C^\bullet,D_\bullet]$, $U^\varphi_{CZ}$ preserves the joint code space and acts on the logical basis states as a pattern $T$ of logical $\overline{CZ}$ gates. $0$-cycles in the same class of $H_0([C^\bullet,D_\bullet])$ act identically on the code space.
--   2. For every $(-1)$-cycle $\varphi$, the surgery gadget $M^\varphi_Z$ of Eq. (33), followed by a Pauli correction, measures the logical operators $\bar Z_{\varphi_*([c_i])}$ in the sense of Theorem III.8. Homologous $(-1)$-cycles measure the same operators.
--   3. Exhaustiveness: every pattern $T$ of logical $\overline{CZ}$ gates between the logical qubits of $C$ and $D$ is implemented exactly by some $U^\varphi_{CZ}$. Every list $\bar Z_{v_1},\dots,\bar Z_{v_r}$ of logical $Z$ operators on $D$ whose span has dimension at most $\dim H^{-1}(C)$ is measured by some gadget $M^\varphi_Z$.
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based"; the code only involves degrees $-1,0,1$, and truncating complexes to the degrees $[-K,K]$ ($K\ge1$) keeps the code, its (co)homology in degree $0$ and every chain map, so the bounded statement implies the general one
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - encoding: the action of an operator on the code space (a logical gate) → equality on every logical computational basis state $|\bar s\rangle$ (the uniform superposition over a coset $\sum_\alpha s_\alpha\,\mathrm{xrep}_\alpha+\operatorname{im}d_0$, unnormalized), for every choice of logical basis; reason: these states span the code space; normalization and linear extension change nothing
--   - encoding: projective measurements with random outcomes; the measured ancilla qubits are left in a product state → for every outcome string, the Kraus map $\langle b_m|\otimes 1$ of the single-qubit measurements in the stated bases (unnormalized; zero-probability outcomes give the zero vector); the measured qubits are left in the product of the measured eigenstates by this model; reason: this is the standard projective-measurement model; "product state of $C$" holds by construction
--   - encoding: the hypergraph cluster state of $C$ (Definition III.6) → any vector of the joint $+1$ eigenspace of the stabilizers of Eq. (31); reason: Definition III.6 defines the state by these stabilizers; a vector of the eigenspace is a multiple of the state (the zero vector makes the claim trivial)
--   - encoding: "if two circuits (gadgets) act differently, they are labeled by different homology classes" → homologous cycles act identically on the code space (measure the same logical operators); reason: the contrapositive
--   - correction: "for any Pauli $Z$ measurement on logical qubits, there is a code surgery gadget $M^\varphi_Z$ labeled by a class of $H_{-1}([C^\bullet,D_\bullet])$" → every list of logical $\bar Z$ operators whose span has dimension $\le\dim H^{-1}(C)$ is measured by some $M^\varphi_Z$; reason: with $C$ fixed, $M^\varphi_Z$ measures the image $\varphi_*(H^{-1}(C))$, of dimension at most $\dim H^{-1}(C)$; the proof (Appendix A 2-3, p. 60) says "provided that the dimension of $H^{-1}(C_{(1)})$ is large enough". Counterexample to the printed clause: $H^{-1}(C)=0$ (e.g. $C_{-1}=0$) and any nontrivial logical $\bar Z$ of $D$. The excluded cases are exactly those with too small $H^{-1}(C)$
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Theorem III.15, pp. 18-19 (restated p. 57)

import Mathlib
import Definitions.hex_cf.hex_a7.Def_ChainMapHierarchy_Surgery

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Theorem III.15** (Clifford logic and the homology of the chain map complex),
arXiv:2609.02999v1, pp. 18-19 (restated p. 57).

Let `C`, `D` be based chain complexes over `𝔽₂`, `LC`, `LD` logical bases, `{[c_i]}` a basis of
`H^{-1}(C)` with cocycle representatives, and `ψ_anc` any state of the hypergraph cluster state
space of `C`.
1. Every `0`-cycle `φ` of `[C^•, D_•]` gives a logical `CZ` circuit `U^φ_CZ` (it preserves the joint
   code space and acts on the logical basis states as a pattern of logical `CZ̄` gates); `0`-cycles
   in the same homology class of `H_0([C^•, D_•])` act identically on the code space.
2. Every `(-1)`-cycle `φ` gives the code-surgery gadget `M^φ_Z` (Eq. (33)), which measures the
   logical `Z̄` operators `Z̄_{φ_*([c_i])}` (after a Pauli correction); `(-1)`-cycles in the same
   homology class of `H_{-1}([C^•, D_•])` measure the same pattern.
3. Exhaustiveness: every pattern `T` of logical `CZ̄` gates between the logical qubits of `C` and
   `D` is implemented by some `U^φ_CZ`; and every list of logical `Z̄` operators `Z̄_{v_1}, …,
   Z̄_{v_r}` on `D` whose span has dimension at most `dim H^{-1}(C)` is measured by some gadget
   `M^φ_Z`. -/
theorem theorem_III_15 (C D : F2Complex) (hC : C.IsChainComplex) (hD : D.IsChainComplex)
    (LC : LogicalBasis C) (LD : LogicalBasis D) (cb : CohomBasis C (-1))
    (ψa : State (ClusterQ C)) (hψa : ψa ∈ clusterSpace C) :
    -- (1) logical CZ gates from `H_0`
    (∀ φ ∈ (chainMapComplex C D).cycles 0,
      Preserves (czGate C D φ) (pairCodeSpace C D) ∧
      ∃ T : Fin LD.k → Fin LC.k → ZMod 2, ∀ (sC : Fin LC.k → ZMod 2) (sD : Fin LD.k → ZMod 2),
        czGate C D φ *ᵥ pairLogState LC LD sC sD =
          sgn2 (∑ α, ∑ β, T β α * sC α * sD β) • pairLogState LC LD sC sD) ∧
    (∀ φ ∈ (chainMapComplex C D).cycles 0, ∀ ψ ∈ (chainMapComplex C D).cycles 0,
      φ - ψ ∈ (chainMapComplex C D).boundaries 0 →
        ∀ v ∈ pairCodeSpace C D, czGate C D φ *ᵥ v = czGate C D ψ *ᵥ v) ∧
    -- (2) logical Z measurements from `H_{-1}`
    (∀ φ ∈ (chainMapComplex C D).cycles (-1),
      ∀ (mX : Cfg (C.BasisAt (-1))) (mZ : Cfg C.Qubit),
        ∃ (a b : D.Qubit → ZMod 2) (lam : Fin cb.k → ZMod 2) (c : ℂ),
          ∀ sD : Fin LD.k → ZMod 2,
            pauliOp a b *ᵥ measureAncZ mZ (measureAncX mX
                (surgeryCZ C D φ *ᵥ surgInit ψa (logState LD sD))) =
              (if ∀ i, ∑ β, sD β * D.pair (LD.xrep β) (applyMap φ (cb.xrep i)) = lam i then c
                else 0) • logState LD sD) ∧
    (∀ φ ∈ (chainMapComplex C D).cycles (-1), ∀ ψ ∈ (chainMapComplex C D).cycles (-1),
      φ - ψ ∈ (chainMapComplex C D).boundaries (-1) →
        ∀ i β, D.pair (LD.xrep β) (applyMap φ (cb.xrep i)) =
          D.pair (LD.xrep β) (applyMap ψ (cb.xrep i))) ∧
    -- (3) exhaustiveness
    (∀ T : Fin LD.k → Fin LC.k → ZMod 2, ∃ φ ∈ (chainMapComplex C D).cycles 0,
      ∀ (sC : Fin LC.k → ZMod 2) (sD : Fin LD.k → ZMod 2),
        czGate C D φ *ᵥ pairLogState LC LD sC sD =
          sgn2 (∑ α, ∑ β, T β α * sC α * sD β) • pairLogState LC LD sC sD) ∧
    (∀ (r : ℕ) (v : Fin r → Fin LD.k → ZMod 2),
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) ≤ cb.k →
      ∃ φ ∈ (chainMapComplex C D).cycles (-1),
        ∀ (mX : Cfg (C.BasisAt (-1))) (mZ : Cfg C.Qubit),
          ∃ (a b : D.Qubit → ZMod 2) (lam : Fin r → ZMod 2) (c : ℂ),
            ∀ sD : Fin LD.k → ZMod 2,
              pauliOp a b *ᵥ measureAncZ mZ (measureAncX mX
                  (surgeryCZ C D φ *ᵥ surgInit ψa (logState LD sD))) =
                (if ∀ i, ∑ β, v i β * sD β = lam i then c else 0) • logState LD sD) := by sorry

end ChainMapHierarchy
