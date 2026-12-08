-- Prove2me | Theorems.hex_d1.hex_04.Thm_ShadowIncapacity_lemma_S7
-- name    : ShadowIncapacity.lemma_S7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:00.518295+00:00
-- url     : https://prove2.me/theorems/d104141e-ea19-50d2-bacc-ebb472ef4038
-- title:
--   Lemma S7 — reduction to output supports; complete shadowing implies M ⪰cRE N
-- statement:
--   Let $N:A\to B$ and $M:A\to E$ be quantum channels such that $M$ provides complete observable shadowing of $N$. Let $U_B$, $U_E$ be the inclusion isometries of $B_0=\operatorname{supp}N(1_A)$ and $E_0=\operatorname{supp}M(1_A)$, and $N_0(X)=U_B^\dagger N(X)U_B$, $M_0(X)=U_E^\dagger M(X)U_E$ (S53). Then $N_0$ and $M_0$ are channels with full-rank identity outputs, $M_0$ provides complete observable shadowing of $N_0$, and $M\succeq_{cRE}N$.
--
--   Differences from the source:
--   - encoding: the inclusion isometries U_B : B_0 → B, U_E : E_0 → E of the subspaces B_0 = supp N(1_A), E_0 = supp M(1_A) → any isometries U_B : ℂ^{k_B} → H_B, U_E : ℂ^{k_E} → H_E with ranges supp N(1_A), supp M(1_A); reason: a subspace is represented through an orthonormal basis; these are exactly the inclusions up to the choice of that basis, and every conclusion is basis independent
--   - encoding: every finite-dimensional reference system R → R = Fin r (ℂ^r) for every r : ℕ, as the first tensor factor; reason: every finite-dimensional Hilbert space is isomorphic to some ℂ^r; same instances
--   - encoding: quantum channels (CPTP maps) → functions on matrices satisfying IsChannel (complex-linear, CP for every reference Fin r, TP); reason: Lean convention; same instances
--   - encoding: relative entropy D with value +∞ off support → EReal-valued relEnt (⊤ off support), base 2; reason: Lean convention; same instances
-- source:
--   arXiv:2607.24693v3, Lemma S7, p. S11, PDF 20

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Lemma S7** (Reduction to output supports; arXiv:2607.24693v3, p. S11). Let `N : A → B` and
`M : A → E` be quantum channels such that `M` provides complete observable shadowing of `N`. Let
`U_B : B₀ → B`, `U_E : E₀ → E` be isometries onto `B₀ = supp N(1_A)` and `E₀ = supp M(1_A)` (with
`B₀ ≅ C^{k_B}`, `E₀ ≅ C^{k_E}`), and `N₀(X) = U_B† N(X) U_B`, `M₀(X) = U_E† M(X) U_E` (S53). Then
`N₀`, `M₀` are channels with full-rank identity outputs, `M₀` provides complete observable
shadowing of `N₀`, and `M ⪰_cRE N`. -/
theorem lemma_S7 {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (N : SOp A B) (M : SOp A E) (hN : IsChannel N) (hM : IsChannel M)
    (hsh : CompleteShadowing M N) {kB kE : ℕ} (UB : Matrix B (Fin kB) ℂ) (UE : Matrix E (Fin kE) ℂ)
    (hUB : UBᴴ * UB = 1) (hUE : UEᴴ * UE = 1)
    (hUBr : LinearMap.range UB.mulVecLin = LinearMap.range (N 1).mulVecLin)
    (hUEr : LinearMap.range UE.mulVecLin = LinearMap.range (M 1).mulVecLin) :
    IsChannel (fun X : Op A => UBᴴ * N X * UB) ∧ IsChannel (fun X : Op A => UEᴴ * M X * UE) ∧
    (UBᴴ * N 1 * UB).PosDef ∧ (UEᴴ * M 1 * UE).PosDef ∧
    CompleteShadowing (fun X : Op A => UEᴴ * M X * UE) (fun X : Op A => UBᴴ * N X * UB) ∧
    CRE M N := by sorry

end ShadowIncapacity
