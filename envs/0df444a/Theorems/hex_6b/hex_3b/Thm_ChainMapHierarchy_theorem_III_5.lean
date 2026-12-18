-- Prove2me | Theorems.hex_6b.hex_3b.Thm_ChainMapHierarchy_theorem_III_5
-- name    : ChainMapHierarchy.theorem_III_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:36:35.176494+00:00
-- url     : https://prove2.me/theorems/6b3b511b-cb12-5c95-8c08-8c6ac6993a7f
-- title:
--   Theorem III.5 — chain maps give logical CZ and CNOT circuits; sparse ⇒ depth $\le2(w-1)+1$
-- statement:
--   Let $C,D$ be based chain complexes over $\mathbb F_2$ with logical bases (bases $\{L\}$ of $H_0$, dual bases $\{L^*\}$ of $H^0$).
--   * For every chain map $\varphi:C^\bullet\to D_\bullet$, $U^\varphi_{CZ}=\prod_{e}CZ^{CD}_{e,\varphi_0(e)}$ preserves the joint code space and acts on it as $\prod_L\overline{CZ}^{CD}_{L,\varphi_*(L^*)}$ (Eq. (24)): $U^\varphi_{CZ}|\bar s_C,\bar s_D\rangle=(-1)^{\sum_{\alpha,\beta}\Phi_*^{\beta\alpha}s_{C,\alpha}s_{D,\beta}}|\bar s_C,\bar s_D\rangle$, where $\Phi_*^{\beta\alpha}$ is the coefficient of $L^D_\beta$ in $\varphi_*(L^\alpha_C)$.
--   * For every chain map $\psi:C^\bullet\to D^\bullet$, $U^\psi_{CNOT}$ preserves the joint code space and acts as $\prod_L\overline{CNOT}^{CD}_{L,\psi_*(L^*)}$ (Eq. (25)): $|\bar s_C,\bar s_D\rangle\mapsto|\bar s_C,\overline{s_D+\Psi_*s_C}\rangle$.
--   * If every row and column of $\varphi_0$ (resp. $\psi_0$) has at most $w$ nonzero entries, $U^\varphi_{CZ}$ (resp. $U^\psi_{CNOT}$) is a circuit of $CZ$ (resp. $\mathrm{CNOT}$) gates of depth at most $2(w-1)+1$.
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based"; the code only involves degrees $-1,0,1$, and truncating complexes to the degrees $[-K,K]$ ($K\ge1$) keeps the code, its (co)homology in degree $0$ and every chain map, so the bounded statement implies the general one
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - encoding: the constituent complexes are sparse → no sparsity hypothesis on the constituent complexes; reason: for one finite complex sparsity is no condition (every finite matrix has bounded row and column weights); the O(1) clauses are carried by explicit hypotheses on the chain or chain map
--   - encoding: the action of an operator on the code space (a logical gate) → equality on every logical computational basis state $|\bar s\rangle$ (the uniform superposition over a coset $\sum_\alpha s_\alpha\,\mathrm{xrep}_\alpha+\operatorname{im}d_0$, unnormalized), for every choice of logical basis; reason: these states span the code space; normalization and linear extension change nothing
--   - reading: "transversal, i.e. constant depth" (O(1), understood along families, p. 10) → depth $\le2(w-1)+1$ when $\varphi_0$ (resp. $\psi_0$) has $\le w$ nonzero entries per row and column; reason: the bound $\ell(\Delta-1)+1$ of Eq. (74) at $\ell=2$; it implies the family statement
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Theorem III.5, pp. 12-13

import Mathlib
import Definitions.hex_86.hex_b8.Def_ChainMapHierarchy_ChainGates

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Theorem III.5** ((Transversal) logical gates from (sparse) chain maps), arXiv:2609.02999v1,
pp. 12-13.

Let `C`, `D` be based chain complexes over `𝔽₂` with logical bases `LC`, `LD` (bases `{L}` of
`H_0` and dual bases `{L^*}` of `H^0`).
* For every chain map `φ : C^• → D_•` (a `0`-cycle of `[C^•, D_•]`), `U^φ_CZ` (Eq. (22)) preserves
  the joint code space and acts on it as `∏_L CZ̄^{CD}_{L, φ_*(L^*)}` (Eq. (24)): on the logical
  basis state `|s̄_C, s̄_D⟩` it multiplies by `(-1)^{Σ_{α,β} Φ_*^{βα} s_{C,α} s_{D,β}}`, where
  `Φ_*^{βα}` is the coefficient of `L^D_β` in `φ_*(L^α_C)`.
* For every chain map `ψ : C^• → D^•` (a `0`-cycle of `[C^•, D^•]`), `U^ψ_CNOT` preserves the joint
  code space and acts on it as `∏_L CNOT̄^{CD}_{L, ψ_*(L^*)}` (Eq. (25)):
  `|s̄_C, s̄_D⟩ ↦ |s̄_C, s̄_D + Ψ_* s_C⟩`.
* If `φ_0` (resp. `ψ_0`) has at most `w` nonzero entries in every row and column (sparse), then
  `U^φ_CZ` (resp. `U^ψ_CNOT`) is a circuit of `CZ` (resp. `CNOT`) gates of depth at most
  `2(w - 1) + 1` (the bound `ℓ(Δ - 1) + 1` of Eq. (74) at `ℓ = 2`): constant depth. -/
theorem theorem_III_5 (C D : F2Complex) (hC : C.IsChainComplex) (hD : D.IsChainComplex)
    (LC : LogicalBasis C) (LD : LogicalBasis D) :
    (∀ φ ∈ (chainMapComplex C D).cycles 0,
      Preserves (czGate C D φ) (pairCodeSpace C D) ∧
      ∀ (sC : Fin LC.k → ZMod 2) (sD : Fin LD.k → ZMod 2),
        czGate C D φ *ᵥ pairLogState LC LD sC sD =
          sgn2 (∑ α, ∑ β, logCZ LC LD φ β α * sC α * sD β) • pairLogState LC LD sC sD) ∧
    (∀ ψ ∈ (ihom C.dual D.dual).cycles 0,
      Preserves (cnotGate C D ψ) (pairCodeSpace C D) ∧
      ∀ (sC : Fin LC.k → ZMod 2) (sD : Fin LD.k → ZMod 2),
        cnotGate C D ψ *ᵥ pairLogState LC LD sC sD =
          pairLogState LC LD sC (sD + fun β => ∑ α, logCNOT LC LD ψ β α * sC α)) ∧
    (∀ φ ∈ (chainMapComplex C D).cycles 0, ∀ w : ℕ,
      MatSparse (fun (e : C.Qubit) (e' : D.Qubit) => φ (e.1, e'.1)) w →
        HasDepthAtMost IsCZGate (2 * (w - 1) + 1) (czGate C D φ)) ∧
    (∀ ψ ∈ (ihom C.dual D.dual).cycles 0, ∀ w : ℕ,
      MatSparse (fun (e : C.Qubit) (e' : D.Qubit) => ψ (e.1, e'.1)) w →
        HasDepthAtMost IsCNOTGate (2 * (w - 1) + 1) (cnotGate C D ψ)) := by sorry

end ChainMapHierarchy
