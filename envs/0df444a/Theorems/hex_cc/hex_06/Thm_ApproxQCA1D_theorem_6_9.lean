-- Prove2me | Theorems.hex_cc.hex_06.Thm_ApproxQCA1D_theorem_6_9
-- name    : ApproxQCA1D.theorem_6_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:19.145298+00:00
-- url     : https://prove2.me/theorems/cc063d13-434e-53ce-bde6-05e94923f00c
-- title:
--   Theorem 6.9 — approximate intersections from approximately commuting expectations
-- statement:
--   There is a universal constant $c$ such that the following holds. Let $M$ be a finite-dimensional C\*-algebra and $P_A,P_B:M\to M$ the Hilbert–Schmidt projections onto unital subalgebras $A,B\subseteq M$. Read all norms of linear maps either (1) as operator norms or (2) as completely bounded norms, the same in the assumption and in (c). If
--   $$\|P_AP_B-P_BP_A\|\le\varepsilon,$$
--   then there is a unital subalgebra $C\subseteq M$ such that
--   1. (a) $C\subset_{c\varepsilon}A$ and $C\subset_{c\varepsilon}B$;
--   2. (b) for all $\delta\ge0$ and all $x\in M$, if $x\in_\delta A$ and $x\in_\delta B$ then $x\in_{c\delta+c\varepsilon}C$;
--   3. (c) $\|P_C-P_AP_B\|\le c\varepsilon$ for the Hilbert–Schmidt projection $P_C$.
--
--   The algebra $C$ is a robust replacement for the intersection $A\cap B$, which can jump under small perturbations; it is the key technical ingredient of the rounding theorem (Theorem 5.1).
--
--   Differences from the source:
--   - reading: a finite-dimensional C*-algebra M with the Hilbert–Schmidt projections P_A, P_B (trace of M not specified) → M a unital ∗-subalgebra of a full matrix algebra Matrix ι ι ℂ = B(ℂ^ι); P_A the orthogonal projection for ⟨x,y⟩ = tr(x* y) of B(ℂ^ι), the maps acting on M; reason: 'Hilbert–Schmidt' refers to operators on a Hilbert space; every finite-dimensional C*-algebra has a faithful unital representation, and for the paper's use (M = A_Ω, a factor) the trace is unique
--   - encoding: ‖f‖_cb = sup over arbitrary algebras C of ‖f ⊗ id_C‖ → for every k and every X ∈ M_k(V), ‖(id_{M_k} ⊗ f)(X)‖ ≤ c‖X‖ (CBNormLE); reason: the supremum over all C equals the supremum over the matrix amplifications M_k (finite-dimensional C embed unitally in some M_k)
--   - encoding: the two readings (operator norm / cb norm) of one theorem → two conjuncts, one per reading, with one constant c; reason: the paper states that either reading holds; one c is the maximum of the two
-- source:
--   D. Ranard, M. Walter, F. Witteveen, Approximate QCAs in one dimension using approximate algebras, arXiv:2603.08702v1, p. 15, Theorem 6.9 (and the paragraph before it: operator-norm and cb-norm readings)

import Mathlib
import Definitions.hex_9c.hex_80.Def_ApproxQCA1D_OpAlg

open scoped Matrix.Norms.L2Operator

namespace ApproxQCA1D

/-- Theorem 6.9 (arXiv:2603.08702v1, p. 15). There is a universal constant `c` such that: let
`A, B` be unital subalgebras of a finite-dimensional C*-algebra `M` (realised in `Matrix ι ι ℂ`)
with Hilbert–Schmidt projections `P_A, P_B : M → M`. Both in the operator norm and in the cb norm
(assumption and conclusion (c) in the same norm): if `‖P_A P_B - P_B P_A‖ ≤ ε`, there is a unital
subalgebra `C ⊆ M` with
(a) `C ⊂_{cε} A` and `C ⊂_{cε} B`;
(b) for all `δ ≥ 0` and `x ∈ M`, `x ∈_δ A` and `x ∈_δ B` imply `x ∈_{cδ + cε} C`;
(c) `‖P_C - P_A P_B‖ ≤ c ε`. -/
theorem theorem_6_9 : ∃ c : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (M A B : StarSubalgebra ℂ (Matrix ι ι ℂ)), A ≤ M → B ≤ M → ∀ ε : ℝ,
    (OpNormLE M (fun x => hsProjAlg A (hsProjAlg B x) - hsProjAlg B (hsProjAlg A x)) ε →
      ∃ C : StarSubalgebra ℂ (Matrix ι ι ℂ), C ≤ M ∧
        NearIncl (C : Set (Matrix ι ι ℂ)) A (c * ε) ∧
        NearIncl (C : Set (Matrix ι ι ℂ)) B (c * ε) ∧
        (∀ δ : ℝ, 0 ≤ δ → ∀ x ∈ M, NearMem x (A : Set (Matrix ι ι ℂ)) δ →
          NearMem x (B : Set (Matrix ι ι ℂ)) δ → NearMem x (C : Set (Matrix ι ι ℂ)) (c * δ + c * ε)) ∧
        OpNormLE M (fun x => hsProjAlg C x - hsProjAlg A (hsProjAlg B x)) (c * ε)) ∧
    (CBNormLE M (fun x => hsProjAlg A (hsProjAlg B x) - hsProjAlg B (hsProjAlg A x)) ε →
      ∃ C : StarSubalgebra ℂ (Matrix ι ι ℂ), C ≤ M ∧
        NearIncl (C : Set (Matrix ι ι ℂ)) A (c * ε) ∧
        NearIncl (C : Set (Matrix ι ι ℂ)) B (c * ε) ∧
        (∀ δ : ℝ, 0 ≤ δ → ∀ x ∈ M, NearMem x (A : Set (Matrix ι ι ℂ)) δ →
          NearMem x (B : Set (Matrix ι ι ℂ)) δ → NearMem x (C : Set (Matrix ι ι ℂ)) (c * δ + c * ε)) ∧
        CBNormLE M (fun x => hsProjAlg C x - hsProjAlg A (hsProjAlg B x)) (c * ε)) := by sorry

end ApproxQCA1D
