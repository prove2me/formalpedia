-- Prove2me | Theorems.hex_4e.hex_5b.Thm_FBConverseQC_theorem_22
-- name    : FBConverseQC.theorem_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:11.845369+00:00
-- url     : https://prove2.me/theorems/4e5b34e5-2be5-5d07-94bf-3349e486a9cf
-- title:
--   Theorem 22 (corrected: $\Omega$ instrument-closed): joint convexity of $\beta^\Omega_\epsilon(\mathcal E^{(0)}\rho_{\tilde AA}\|\mathcal E^{(1)}\rho_{\tilde AA})$ in $(\epsilon,\rho_A)$
-- statement:
--   For operations $\mathcal E^{(0)},\mathcal E^{(1)}\in\mathrm{ops}(A\to B)$ and a class $\Omega$ of bipartite operations which contains $\mathbf{LC1}$ and whose test set is closed under Alice-side instrument preprocessing (for every finite instrument $\{\mathcal N(j)\}$ on $\tilde A$ and tests $T(j)\in\mathbf T^\Omega(\tilde A{:}B)$, $\sum_j(\mathcal N(j)^\dagger\otimes\mathrm{id}_B)T(j)\in\mathbf T^\Omega(\tilde A{:}B)$), the function
--   $$(\epsilon,\rho_A)\mapsto\beta^\Omega_\epsilon(\mathcal E^{(0)}_{B|A}\rho_{\tilde AA}\|\mathcal E^{(1)}_{B|A}\rho_{\tilde AA})\qquad(82)$$
--   is finite and jointly convex on $[0,1]\times\mathrm{states}(A)$.
--
--   Differences from the source:
--   - correction: class of bipartite operations Ω which contains LC1 → Ω contains LC1 and InstrumentClosed Ω (tests of Ω are closed under Alice-side instrument preprocessing Σ_j (N(j)† ⊗ id_B) T(j)); reason: the proof (pp. 8-9) builds the test (90)-(91) from Alice’s instrument (86)-(87) followed, given the outcome j, by the Ω-test T(j), and concludes "this test is also in T^Ω(Ã:B)" since "this implementation uses only one-way classical communication followed by operations in class Ω"; for an arbitrary set of operations containing LC1 this composition need not stay in Ω, so the closure the proof uses is stated; it holds for LC1 and ALL, and for PPT (t_B commutes with Alice-side maps, N(j)† is CP and Σ_j N(j)†(1) = 1), and it follows from the paper’s remark (p. 3) that its classes are closed under composition; excluded: abstract classes containing LC1 whose test sets are not closed under this preprocessing
--   - encoding: convexity of the [0, +∞]-valued function (82) → finiteness on [0,1] × states(A) plus ConvexOn of its toReal; reason: the first clause makes toReal the value
--   - reading: "jointly convex in ϵ and ρ_A" → ConvexOn ℝ (Set.Icc 0 1 ×ˢ states A); reason: the proof takes ϵ_j ∈ [0,1] and ρ_j ∈ states(A), with the typo Σ_j ϵ_j ρ(j)_A = ϵ read as Σ_j λ_j ϵ_j = ϵ, as (92) uses
--   - encoding: β^Ω_ϵ (Definition 3), an infimum that is +∞ when no measurement operation of Ω exists → an EReal-valued infimum; reason: Lean convention; a real infimum would give the junk value 0 on an empty set; same values on every instance of the paper
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Theorem 22, p. 8

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Theorem 22, p. 8, Eq. (82): for operations `E(0), E(1)` and a class `Ω`
containing `LC1`, `(ϵ, ρ_A) ↦ β^Ω_ϵ(E(0) ρ_{ÃA} ‖ E(1) ρ_{ÃA})` is jointly convex on
`[0,1] × states(A)`. (Corrected: `Ω` is also assumed closed under Alice-side instrument
preprocessing of tests, `InstrumentClosed Ω`, which the proof's construction (86)-(91) uses.)
The value is finite on this domain (first clause), so the convexity statement on `toReal` is the
convexity of the extended-real function. -/
theorem theorem_22 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (E0 E1 : QMap a b) (hE0 : IsCPTP E0) (hE1 : IsCPTP E1)
    (Ω : OpClass) (hLC1 : ClassContains Ω classLC1) (hInstr : InstrumentClosed Ω) :
    (∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ {ρ : Matrix a a ℂ | IsState ρ},
        betaOmega Ω p.1 (idTensor a E0 (purif p.2)) (idTensor a E1 (purif p.2)) ≠ ⊤) ∧
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ {ρ : Matrix a a ℂ | IsState ρ})
        (fun p => (betaOmega Ω p.1 (idTensor a E0 (purif p.2)) (idTensor a E1 (purif p.2))).toReal) := by sorry

end FBConverseQC
