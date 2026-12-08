-- Prove2me | Theorems.hex_b0.hex_a7.Thm_CatalyticLorenzRE_theorem_4
-- name    : CatalyticLorenzRE.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:16:58.961894+00:00
-- url     : https://prove2.me/theorems/b0a7679d-ee3a-501a-89ee-157738ff7741
-- title:
--   Theorem 4 — a monotone, Lorenz-continuous classical divergence has a unique QLD extension, equal to both envelopes (17)
-- statement:
--   **Theorem 4.** Let $\mathbb D_{\rm cl}$ be a real-valued classical divergence on finite classical pairs (every finite alphabet) that is monotone under classical relative majorization and Lorenz continuous. Then (i) there is a QLD $\mathbb D$ on finite-dimensional pairs with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ extending $\mathbb D_{\rm cl}$; (ii) any two QLD extensions agree on every such pair; (iii) every QLD extension satisfies $\mathbb D(A)=\sup\{\mathbb D_{\rm cl}(X):A\succ_LX\}=\inf\{\mathbb D_{\rm cl}(X):X\succ_LA\}$, $X$ ranging over finite classical pairs (least upper bound and greatest lower bound of the value sets); (iv) the lower envelope equals the upper envelope (17). No continuity of the quantum extension is assumed.
--
--   Differences from the source:
--   - encoding: real-valued functional on finite-dimensional pairs (ρ,σ) with supp ρ ⊆ supp σ, of every dimension d ⩾ 1 → `D : Pair → ℝ` on raw data `(ι, ρ, σ)` (ι any finite type); every hypothesis and conclusion quantifies only over `Pair.IsQ` pairs (density matrices, range ρ ⊆ range σ); reason: ι = Fin d gives every dimension; values on other data never enter; the conditions only involve guessing probabilities and hockey-stick curves, which are invariant under relabelling ι; same instances
--   - encoding: classical pair X = (p,q) on a finite alphabet, identified with the diagonal pair (p. 4); classical restriction → `CPair` on `Fin n` with the diagonal embedding `CPair.toPair`; `restr D X = D (diag p, diag q)`; "finite classical" = `CPair.IsFin` (p, q ∈ Prob(n), supp p ⊆ supp q); reason: the paper's identification of classical pairs with diagonal pairs; every finite alphabet is some Fin n
--   - encoding: uniform continuity on L_R in ‖h_X − h_Y‖∞ (Definition 3) → `LorenzCont`: ∀ R ⩾ 1, ∀ ε > 0, ∃ δ > 0, X, Y ∈ L_R with |h_X(γ) − h_Y(γ)| ⩽ δ for all γ ⩾ 0 give |D X − D Y| ⩽ ε; reason: equivalent form of uniform continuity in the sup distance (non-strict inequalities after halving δ, ε)
--   - encoding: "has a unique QLD extension … given by (17)" → three conjuncts: existence, uniqueness, and `IsLUB`/`IsGLB` of the envelope value sets at D A, plus the literal equality (17) of `sSup`/`sInf`; reason: the theorem's three assertions; `IsLUB`/`IsGLB` states the envelope identities without relying on the real sSup convention for unbounded sets
--   - encoding: classical relative majorization → a column-stochastic matrix (possibly changing the alphabet) mapping p ↦ p′, q ↦ q′; reason: the classical definition of relative majorization (p. 1, p. 3)
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Theorem 4, p. 4

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Theorem 4** (arXiv:2607.01712v4, Theorem 4 and (16)-(17), p. 4). Every classical divergence
that is monotone under (classical) relative majorization and Lorenz continuous has a QLD extension
to finite-dimensional pairs with `supp ρ ⊆ supp σ`; any two QLD extensions agree; every QLD
extension equals both envelopes (16) (the supremum of `𝔻_cl(X)` over finite classical `X` with
`A ≻_L X`, and the infimum over `X ≻_L A`); in particular the lower envelope equals the upper
envelope, (17). -/
theorem theorem_4 (Dcl : CPair → ℝ) (hmono : ClassRelMajMono Dcl) (hcont : LorenzCont Dcl) :
    (∃ D : Pair → ℝ, IsQLD D ∧ Extends D Dcl) ∧
    (∀ D₁ D₂ : Pair → ℝ, IsQLD D₁ → Extends D₁ Dcl → IsQLD D₂ → Extends D₂ Dcl →
      ∀ A : Pair, A.IsQ → D₁ A = D₂ A) ∧
    (∀ D : Pair → ℝ, IsQLD D → Extends D Dcl → ∀ A : Pair, A.IsQ →
      IsLUB (lowerSet Dcl A) (D A) ∧ IsGLB (upperSet Dcl A) (D A)) ∧
    (∀ A : Pair, A.IsQ → lowerEnv Dcl A = upperEnv Dcl A) := by sorry

end CatalyticLorenzRE
