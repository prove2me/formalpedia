-- Prove2me | Theorems.hex_cf.hex_b6.Thm_CatalyticLorenzRE_corollary_9
-- name    : CatalyticLorenzRE.corollary_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:34.957879+00:00
-- url     : https://prove2.me/theorems/cfb65816-1d14-5feb-bf4b-fc3796cbf958
-- title:
--   Corollary 9 — Umegaki relative entropy is the only additive QLD with Lorenz-continuous classical restriction and 𝔻((1,0)‖(1/2,1/2)) = 1
-- statement:
--   **Corollary 9.** (Existence) Umegaki relative entropy $D$ is a QLD, its classical restriction is Lorenz continuous, it is additive on independent pairs ($D(A\otimes B)=D(A)+D(B)$) and $D((1,0)\|(1/2,1/2))=1$. (Uniqueness) Every real-valued QLD $\mathbb D$ on finite-dimensional pairs with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ with these properties equals $D$ on every such pair.
--
--   Differences from the source:
--   - encoding: real-valued functional on finite-dimensional pairs (ρ,σ) with supp ρ ⊆ supp σ, of every dimension d ⩾ 1 → `D : Pair → ℝ` on raw data `(ι, ρ, σ)` (ι any finite type); every hypothesis and conclusion quantifies only over `Pair.IsQ` pairs (density matrices, range ρ ⊆ range σ); reason: ι = Fin d gives every dimension; values on other data never enter; the conditions only involve guessing probabilities and hockey-stick curves, which are invariant under relabelling ι; same instances
--   - encoding: classical pair X = (p,q) on a finite alphabet, identified with the diagonal pair (p. 4); classical restriction → `CPair` on `Fin n` with the diagonal embedding `CPair.toPair`; `restr D X = D (diag p, diag q)`; "finite classical" = `CPair.IsFin` (p, q ∈ Prob(n), supp p ⊆ supp q); reason: the paper's identification of classical pairs with diagonal pairs; every finite alphabet is some Fin n
--   - encoding: uniform continuity on L_R in ‖h_X − h_Y‖∞ (Definition 3) → `LorenzCont`: ∀ R ⩾ 1, ∀ ε > 0, ∃ δ > 0, X, Y ∈ L_R with |h_X(γ) − h_Y(γ)| ⩽ δ for all γ ⩾ 0 give |D X − D Y| ⩽ ε; reason: equivalent form of uniform continuity in the sup distance (non-strict inequalities after halving δ, ε)
--   - encoding: D(ρ‖σ) = Tr ρ(log₂ ρ − log₂ σ) (3) → `umegaki A = (Re Tr ρ ln ρ − Re Tr ρ ln σ)/ln 2`, matrix logarithms by functional calculus with ln 0 := 0; reason: under supp ρ ⊆ supp σ this is the paper's finite value (logarithms on supports)
--   - reading: QLD (Definition 2), values unspecified → real-valued `D : Pair → ℝ`; reason: Lorenz continuity of the classical restriction is uniform continuity of a real function, and the brief records QLDs as real-valued
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Corollary 9, p. 6

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Corollary 9** (arXiv:2607.01712v4, Corollary 9, p. 6). Umegaki relative entropy is the only QLD
with Lorenz-continuous classical restriction that is additive on independent pairs and normalized
by `𝔻((1,0)‖(1/2,1/2)) = 1`: Umegaki relative entropy has these properties, and every real-valued
functional with them equals it on all finite-dimensional pairs with `supp ρ ⊆ supp σ`. -/
theorem corollary_9 :
    (IsQLD umegaki ∧ LorenzCont (restr umegaki) ∧ IsAdditive umegaki ∧
      umegaki (CPair.binary (1 / 2)).toPair = 1) ∧
    ∀ D : Pair → ℝ, IsQLD D → LorenzCont (restr D) → IsAdditive D →
      D (CPair.binary (1 / 2)).toPair = 1 → ∀ A : Pair, A.IsQ → D A = umegaki A := by sorry

end CatalyticLorenzRE
