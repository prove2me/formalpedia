-- Prove2me | Theorems.hex_ad.hex_36.Thm_QCEquivAnd_claim_4_1
-- name    : QCEquivAnd.claim_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:08.760227+00:00
-- url     : https://prove2.me/theorems/ad361c04-6c0e-54df-947d-5279a9c8dd89
-- title:
--   Claim 4.1 — lifted restrictions ignore masked variables and keep full degree
-- statement:
--   Let $f:\{0,1\}^n\to\{0,1\}$, let $D$ be a semi-adaptive max-degree restriction tree for $f$, and let $D\circ\mathrm{And}_2$ be its lifted restrictions (Algorithm 1). For every $\rho\in D\circ\mathrm{And}_2$:
--   1. the restricted function $(f\circ\mathrm{And}_2)|_\rho$ does not depend on the masked variables $M(\rho)$;
--   2. $$\deg\bigl(\mathbb E_{x_{M(\rho)}}[(f\circ\mathrm{And}_2)|_\rho]\bigr)=\deg\bigl((f\circ\mathrm{And}_2)|_\rho\bigr)=|\rho^{-1}(*)|.$$
--
--   Masking keeps the full degree on the starred variables while making the restricted function insensitive to the masked ones.
--
--   Differences from the source:
--   - reading: deg(Q|ρ) when Q|ρ is the zero polynomial (max of an empty set) → deg(0) = 0 (`MLPoly.deg` is the supremum in ℕ); reason: Example 3.5 (p. 10) states deg(Or_n|ρ) = |ρ⁻¹(∗)| = 0 for the all-zero ρ ∈ D, where Or_n|ρ = 0, so the paper reads the degree of the zero polynomial as 0
--   - encoding: (f∘And2)|ρ and its average as functions of the free variables → functions on the whole 2n-cube that do not depend on the fixed variables; part 1 as: two points agreeing off M(ρ) give the same value; reason: a function of the free variables is the same as a function on the cube that ignores the fixed ones
--   - encoding: Definition 3.2's max-degree restriction of a nonzero polynomial → IsMaxDegree for every Q, so f ≡ 0 is admitted; reason: for f ≡ 0 the paper's notion is undefined; in Lean a max-degree tree for 0 has depth 0 (every leaf has no star), an extra degenerate case outside the paper's definition; no instance with f ≢ 0 changes
-- source:
--   S. K. Bhattacharya, F. Byramji, A. Chattopadhyay, Y. Dahiya, S. Lovett, Quantum–Classical Equivalence for And-Functions, arXiv:2606.03249v1, p. 13, Claim 4.1

import Mathlib
import Definitions.hex_61.hex_dd.Def_QCEquivAnd_Lift

namespace QCEquivAnd

/-- Claim 4.1 (arXiv:2606.03249v1, p. 13): let `D` be a semi-adaptive max-degree restriction tree
for `f` and `D ∘ And2` its lifted restrictions (Algorithm 1). For every `ρ ∈ D ∘ And2`:
1. `(f ∘ And2)|ρ` does not depend on the masked variables `M(ρ)`;
2. `deg(𝔼_{x_{M(ρ)}}[(f ∘ And2)|ρ]) = deg((f ∘ And2)|ρ) = |ρ⁻¹(∗)|`. -/
theorem claim_4_1 {n d : ℕ} (f : Cube (Fin n) → Bool) (D : Finset (Restriction (Fin n)))
    (hD : IsSemiAdaptiveTree d D) (hmax : IsMaxDegTree (toPoly (boolFn f)) D)
    (ρ : LRestriction (Fin n ⊕ Fin n)) (hρ : ρ ∈ liftFamily D) :
    (∀ z z' : Cube (Fin n ⊕ Fin n), (∀ v, v ∉ ρ.masked → z v = z' v) →
        restrictL ρ (boolFn (andFunCube f)) z = restrictL ρ (boolFn (andFunCube f)) z') ∧
    fnDeg (expectOver ρ.masked (restrictL ρ (boolFn (andFunCube f)))) =
        fnDeg (restrictL ρ (boolFn (andFunCube f))) ∧
    fnDeg (restrictL ρ (boolFn (andFunCube f))) = ρ.stars.card := by sorry

end QCEquivAnd
