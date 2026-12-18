-- Prove2me | Theorems.hex_5e.hex_9a.Thm_WeldedTreeLB_corollary_2_8
-- name    : WeldedTreeLB.corollary_2_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:55.386502+00:00
-- url     : https://prove2.me/theorems/5e9ad942-4e40-521b-b618-9c20c3d425ca
-- title:
--   Corollary 2.8 — soundness of expanding oracles (42), (43)
-- statement:
--   Let $N<M$, $\varepsilon_{\mathrm{perm}}$ a soundness bound and $\nu_{\mathrm{perm}}$ a reachable-validity bound ($\sigma_{\mathrm{perm}}$ by (36)). For every encoding, finite workspace and algorithm making $q<M$ forward/inverse queries, with $\rho^{(f)}_A$ its final reduced state for a uniformly random injection $f:[N]\hookrightarrow[M]$ and $\rho^{(\mathrm{ciO})}_A$, $\rho^{(\overline{\mathrm{ciO}})}_A$ (subnormalized) its final reduced states with $\mathrm{ciO}$, $\overline{\mathrm{ciO}}$ from the empty database: $\tfrac12\|\rho^{(f)}_A-\rho^{(\mathrm{ciO})}_A\|_1\le\varepsilon_{\mathrm{perm}}(2q,M)$ and $\tfrac12\|\rho^{(f)}_A-\rho^{(\overline{\mathrm{ciO}})}_A\|_1\le\varepsilon_{\mathrm{perm}}(2q,M)+\sigma_{\mathrm{perm}}(2q,M)+4q\sqrt{2N/(M-q)}$.
--
--   Differences from the source:
--   - encoding: a quantum algorithm with arbitrary workspace and operations between queries → a unit initial state of the query registers and a finite workspace W, and unitaries U_0, …, U_q on all registers (oracle acting as O ⊗ I_W); reason: the standard purified query model; intermediate measurements are deferred
--   - generalization: elements of [M] have "fixed distinct bit-string encodings" (p. 5) → the statement holds for every injective encoding enc : [M] ↪ {0,1}^k; reason: a fixed encoding is one instance of the quantifier
--   - reading: ε_perm, "a uniform trace-distance soundness bound for q queries to a compressed permutation on a set of size L" (p. 9) → IsSoundnessBound eps: ½‖ρ^(perm) − ρ^(cpO)‖₁ ≤ eps q L for every L, encoding of [L], finite workspace, algorithm and q; reason: "uniform" read as uniform over algorithms, workspaces and encodings; the result is stated for every such eps
--   - reading: ν_perm, "a nondecreasing bound on ‖(1 − Π̄)|ψ⟩‖ for normalized states reached after at most r ordinary permutation queries, with the next query prepared" (p. 9) → IsReachValidityBound nu: monotone in r, and ‖ψ − Π̄ψ‖ ≤ nu r L for every state run U cpO (init ⊗ |∅⟩) j with j ≤ r, over any workspace and encoding; reason: literal reading; a circuit using another register for its permutation queries is equivalent after register swaps absorbed in the unitaries
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Corollary 2.8, p. 10

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm
import Definitions.hex_80.hex_74.Def_WeldedTreeLB_Injective

namespace WeldedTreeLB

/-- **Corollary 2.8** (Soundness of expanding oracles; arXiv:2609.26712v1, Corollary 2.8, p. 10,
eqs. (42), (43)). Let `N < M`, let `ε_perm` be a soundness bound and `ν_perm` a reachable-validity
bound (`σ_perm` by (36)). For every encoding, finite workspace and algorithm making `q < M`
queries (forward and inverse) to the injection oracle, with `ρ^{(f)}` its final reduced state for a
uniformly random injection `f : [N] ↪ [M]` and `ρ^{(ciO)}`, `ρ^{(ciO̅)}` (subnormalized) its final
reduced states with `ciO` and `ciO̅` from the empty database:
`½‖ρ^{(f)} − ρ^{(ciO)}‖₁ ≤ ε_perm(2q, M)` and
`½‖ρ^{(f)} − ρ^{(ciO̅)}‖₁ ≤ ε_perm(2q, M) + σ_perm(2q, M) + 4q√(2N/(M − q))`. -/
theorem corollary_2_8 (eps nu : ℕ → ℕ → ℝ) (heps : IsSoundnessBound eps)
    (hnu : IsReachValidityBound nu) (N M k : ℕ) (enc : Fin M ↪ Bits k) (hNM : N < M)
    (W : Type) [Fintype W] [DecidableEq W] (init : Hil (CPReg M k × W))
    (U : ℕ → Op (CPReg M k × W)) (hA : IsAlg init U) (q : ℕ) (hq : q < M) :
    (1 / 2 : ℝ) * traceNorm (injRho N enc init U q - reduced (ciOState N enc init U q)) ≤
        eps (2 * q) M ∧
    (1 / 2 : ℝ) * traceNorm (injRho N enc init U q - reduced (ciObarState N enc init U q)) ≤
        eps (2 * q) M + sigmaPerm nu (2 * q) M + 4 * q * Real.sqrt (2 * N / ((M : ℝ) - q)) := by sorry

end WeldedTreeLB
