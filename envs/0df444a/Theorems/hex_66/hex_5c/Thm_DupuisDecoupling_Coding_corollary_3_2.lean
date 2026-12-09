-- Prove2me | Theorems.hex_66.hex_5c.Thm_DupuisDecoupling_Coding_corollary_3_2
-- name    : DupuisDecoupling.Coding.corollary_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:18.382615+00:00
-- url     : https://prove2.me/theorems/665c3543-1dbf-53d2-abdb-2d9c0bef163a
-- title:
--   Corollary 3.2 (corrected: a partial isometry $U^{B\to C}$, an isometry when $|B|\le|C|$): $\|U\cdot\psi^{AB}-\phi^{AC}\|_1\le2\sqrt\varepsilon$
-- statement:
--   Let $|\psi\rangle^{AB}$ and $|\phi\rangle^{AC}$ be pure states with $\|\psi^A-\phi^A\|_1\le\varepsilon$. Then there is a partial isometry $U^{B\to C}$, which is an isometry whenever $|B|\le|C|$, such that
--   $$\|U^{B\to C}\cdot\psi^{AB}-\phi^{AC}\|_1\le2\sqrt\varepsilon.$$
--   For $|B|\le|C|$ this is the printed statement.
--
--   Differences from the source:
--   - correction: there exists an isometry U^{B→C} with ‖U·ψ^{AB} − ϕ^{AC}‖₁ ≤ 2√ε → there exists a partial isometry U^{B→C}, an isometry when |B| ≤ |C|, with the same bound; reason: the printed claim is false whenever |B| > |C|, since then no isometry B → C exists: A trivial, |B| = 2, |C| = 1, ψ = |0⟩^B, ϕ = 1, ε = 0 satisfies the hypothesis. The printed proof obtains a partial isometry from Uhlmann's theorem (Theorem 3.1, p. 33) and concludes with Lemma 2.2; for |B| ≤ |C| the optimal partial isometry extends to an isometry without changing the overlap, so every instance of the printed claim that can hold is kept. Excluded cases: none (the isometry requirement is dropped only when |B| > |C|)
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Corollary 3.2, p. 34

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_73.hex_e7.Def_DupuisDecoupling_Coding_Basic

/-!
Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1,
Corollary 3.2, p. 34 (PDF 46).

"Corollary 3.2. Let |ψ⟩^{AB} and |ϕ⟩^{AC} be two quantum states such that ‖ψ^A − ϕ^A‖₁ ⩽ ε. Then
there exists an isometry U^{B→C} such that ‖(U^{B→C} · ψ^{AB}) − ϕ^{AC}‖₁ ⩽ 2√ε."

Corrected: when `|B| > |C|` no isometry `B → C` exists, so the printed claim fails (e.g. `A`
trivial, `|B| = 2`, `|C| = 1`, `ψ = |0⟩^B`, `ϕ = 1`, `ε = 0`). The proof obtains a partial
isometry from Uhlmann's theorem (Theorem 3.1). The Lean statement gives a partial isometry, which
is an isometry whenever `|B| ⩽ |C|` (every case in which the printed claim can hold).
-/

open Matrix
open scoped Kronecker

namespace DupuisDecoupling.Coding

/-- **Corollary 3.2 (corrected: partial isometry; an isometry when `|B| ⩽ |C|`).** If pure
states `ψ^{AB}`, `ϕ^{AC}` have `‖ψ^A − ϕ^A‖₁ ⩽ ε`, there is a partial isometry `U : B → C`, an
isometry if `|B| ⩽ |C|`, with `‖U · ψ^{AB} − ϕ^{AC}‖₁ ⩽ 2√ε`. -/
theorem corollary_3_2 {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] (ψ : a × b → ℂ) (ϕ : a × c → ℂ) (hψ : IsUnitVec ψ)
    (hϕ : IsUnitVec ϕ) (ε : ℝ)
    (h : WildeQIT.traceNorm (WildeQIT.partialTraceRight (ketbra ψ) -
      WildeQIT.partialTraceRight (ketbra ϕ)) ≤ ε) :
    ∃ U : Matrix c b ℂ, DupuisDecoupling.Decoupling.IsPartialIsometry U ∧
      (Fintype.card b ≤ Fintype.card c → IsIsometry U) ∧
      WildeQIT.traceNorm (ketbra (((1 : Matrix a a ℂ) ⊗ₖ U) *ᵥ ψ) - ketbra ϕ) ≤
        2 * Real.sqrt ε := by sorry

end DupuisDecoupling.Coding
