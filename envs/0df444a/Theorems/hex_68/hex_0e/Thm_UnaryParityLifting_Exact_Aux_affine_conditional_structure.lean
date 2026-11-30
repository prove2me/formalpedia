-- Prove2me | Theorems.hex_68.hex_0e.Thm_UnaryParityLifting_Exact_Aux_affine_conditional_structure
-- name    : UnaryParityLifting.Exact.Aux.affine_conditional_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:37.632055+00:00
-- url     : https://prove2.me/theorems/680e08b8-1026-562c-b515-86c0e1bb9b6c
-- title:
--   Structure of the conditional affine probability $h_\sigma$
-- statement:
--   Let $A\subseteq\mathbb F_2^{mN}$ be an affine subspace (possibly empty). There is a linear subspace $L\subseteq\mathbb F_2^{mN}$ (for nonempty $A$: the space of linear combinations of the defining equations, $L=\mathrm{rowspan}(M)$ when $A=\{X:MX=c\}$) with the following property. Let $\sigma=(\sigma_1,\dots,\sigma_N)$ be pairs $\sigma_i=(\sigma_{i,0},\sigma_{i,1})$ of partial assignments in $\{0,1,*\}^m$ whose two components have stars in the same positions. For $z\in\{0,1\}^N$ let
--   $$h_\sigma(z)=\Pr_q\big[X(\sigma,z,q)\in A\big],$$
--   where $X(\sigma,z,q)$ applies $\sigma_{i,z_i}$ in block $i$ and fills all stars with independent uniform bits $q$. With
--   $$L_\sigma=\{w\in L:(w_i)_j=0\text{ whenever }\sigma_{i,0}(j)=*\},\qquad T_\sigma=\{i:w_i\neq0\text{ for some }w\in L_\sigma\},$$
--   we have
--
--   1. $0\le h_\sigma(z)\le1$;
--   2. $h_\sigma$ depends only on $z_{T_\sigma}$;
--   3. $\|h_\sigma\|_1\le|L_\sigma|/|L|$ (Walsh–Fourier norm on $\{0,1\}^N$).
--
--   This is Step 1 of the proof of Lemma 3.8 (p.11–12), culminating in (3.10)–(3.11).
--
--   **Formalization Note** $h_\sigma(z)$ is written out as $\sum_X\prod_i\Pr[\text{block } i\text{ of the completion of }\sigma_{i,z_i}\text{ is }X_i]\cdot\mathbf 1_A(X)$. Item 3 is stated multiplied out: $\|h_\sigma\|_1\cdot|L|\le|L_\sigma|$. $L$ is existential (a finite set containing $0$ and closed under addition).
-- source:
--   Alekseev, Lifting to Unary Sherali–Adams over Parities, STOC 2027 submission #567 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/567.pdf, pp.11–12, proof of Lemma 3.8, Step 1, (3.9)–(3.11)

import Mathlib
import Definitions.hex_d0.hex_d2.Def_UnaryParityLifting_Exact_partialAssignments
import Definitions.hex_81.hex_39.Def_UnaryParityLifting_Exact_affineIndicators
import Definitions.hex_d3.hex_82.Def_FourierEntropyApprox_fourierCoeff

namespace UnaryParityLifting.Exact.Aux

theorem affine_conditional_structure {m N : ℕ}
    (A : AffineSubspace (ZMod 2) ((Fin N × Fin m) → ZMod 2)) :
    ∃ L : Finset ((Fin N × Fin m) → ZMod 2), 0 ∈ L ∧ (∀ a ∈ L, ∀ b ∈ L, a + b ∈ L) ∧
      ∀ σ : Fin N → SamplerPair m, (∀ i j, (σ i).1 j = none ↔ (σ i).2 j = none) →
        (∀ z : Fin N → Bool, 0 ≤ (∑ X : Fin N × Fin m → Bool,
            (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) *
              affineIndicator A X) ∧
          (∑ X : Fin N × Fin m → Bool,
            (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) *
              affineIndicator A X) ≤ 1) ∧
        (∀ z z' : Fin N → Bool, (∀ i, (∃ w ∈ L, (∀ i' j, (σ i').1 j = none → w (i', j) = 0) ∧
              ∃ j, w (i, j) ≠ 0) → z i = z' i) →
          (∑ X : Fin N × Fin m → Bool,
            (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) *
              affineIndicator A X) =
          (∑ X : Fin N × Fin m → Bool,
            (∏ i, completionProbability (selectPartial (σ i) (z' i)) (fun j => X (i, j))) *
              affineIndicator A X)) ∧
        FourierEntropyApprox.spectralNorm (fun z => ∑ X : Fin N × Fin m → Bool,
            (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) *
              affineIndicator A X) * (L.card : ℝ) ≤
          ((L.filter (fun w => ∀ i j, (σ i).1 j = none → w (i, j) = 0)).card : ℝ) := by sorry

end UnaryParityLifting.Exact.Aux
