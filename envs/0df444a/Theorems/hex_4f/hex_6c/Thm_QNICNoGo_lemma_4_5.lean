-- Prove2me | Theorems.hex_4f.hex_6c.Thm_QNICNoGo_lemma_4_5
-- name    : QNICNoGo.lemma_4_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:06.655907+00:00
-- url     : https://prove2.me/theorems/4f6cf9e3-216c-5080-89c3-8ba59d1930b9
-- title:
--   Lemma 4.5: classical extensions of close maps
-- statement:
--   Let $\Theta$ be a retraction onto a downward-closed set $\mathcal M\subseteq CP(A,B)$, and $X,Y:L(A)\to L(B)$ completely positive trace-nonincreasing maps with $\Theta(Y)=Y$ and $\|X-Y\|_\diamond\le\varepsilon$. Let $X'=\sum_cX_c\otimes|c\rangle\langle c|_C$ with $\sum_cX_c=X$ be a classical extension of $X$. Then there is $Y':L(A)\to L(B\otimes C)$ with
--   $$(\Theta\otimes1_C)(Y')=Y'\qquad\text{and}\qquad\|X'-Y'\|_\diamond\le2\sqrt\varepsilon.$$
--   This is the step from QCA security to retrospective security (Lemma 4.4).
--
--   Differences from the source:
--   - reading: Θ a retraction (a supermap) → Θ physically realizable: Θ(N) = Y ∘ (N ⊗ 1_E) ∘ X with subchannels X, Y; reason: standing convention of p. 8 ("we are only concerned with physically realizable supermaps"); it gives the diamond-norm contractivity the proof uses
--   - reading: "X′ a classical extension of X" with X′ = Σ_c X_c ⊗ |c⟩⟨c| → each X_c completely positive; reason: a classical extension of a CP map is CP (p. 16: "output on C always classical"); the proof takes a Stinespring dilation of X′
-- source:
--   Spooner, Tromanhauser, On Removing Interaction from Quantum Proofs, arXiv:2609.38387v1, Lemma 4.5, p. 17

import Definitions.hex_99.hex_19.Def_QNICNoGo_Supermap

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QNICNoGo

/-- **Lemma 4.5** (p. 17). Let `Θ` be a (physically realizable) retraction onto a downward-closed set
`M ⊆ CP(A, B)`, and `X, Y` completely positive trace-nonincreasing maps with `Θ(Y) = Y` and
`‖X − Y‖⋄ ≤ ε`. If `X′ = ∑_c X_c ⊗ |c⟩⟨c|_C` with `∑_c X_c = X` is a classical extension of `X`,
there is `Y′ : L(A) → L(B ⊗ C)` with `(Θ ⊗ 1_C)(Y′) = Y′` and `‖X′ − Y′‖⋄ ≤ 2√ε`. -/
theorem lemma_4_5 {α β C : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype C] [DecidableEq C]
    (Θ : SMap α β α β) (hΘ : PhysReal Θ) (Mset : Set (LMap α β))
    (hMcp : ∀ m ∈ Mset, IsCP m) (hret : IsRetraction Θ Mset) (hdown : DownClosed Mset)
    (X Y : LMap α β) (hX : IsSubchannel X) (hY : IsSubchannel Y) (hΘY : Θ Y = Y)
    (ε : ℝ) (hXY : dnorm (X - Y) ≤ ε)
    (Xc : C → LMap α β) (hXc : ∀ c, IsCP (Xc c)) (hsum : ∑ c, Xc c = X) :
    ∃ Y' : LMap α (β × C), smapTensorC C Θ Y' = Y' ∧
      dnorm (classExt Xc - Y') ≤ 2 * Real.sqrt ε := by sorry

end QNICNoGo
