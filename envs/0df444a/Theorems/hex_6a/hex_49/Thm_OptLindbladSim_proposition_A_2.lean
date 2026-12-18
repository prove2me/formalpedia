-- Prove2me | Theorems.hex_6a.hex_49.Thm_OptLindbladSim_proposition_A_2
-- name    : OptLindbladSim.proposition_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:49.343424+00:00
-- url     : https://prove2.me/theorems/6a49a9b4-f31e-5e87-b332-f01cb89e5a01
-- title:
--   Proposition A.2 — every ordered product of S_11(0), Δ_1, Δ_0 with r Δ_1 and u Δ_0 has norm ≤ θ^{r/2+u} √C(J+r,r) C(J+u,u)
-- statement:
--   Let $J\ge1$, $\delta\ge0$, $\alpha_H,\alpha_B>0$ with $\alpha\delta\le1/2$, and let $(U_H,U_B)$ satisfy (4)-(5). For every word $X_1,\dots,X_L$ with letters in $\{S_{11}(0),\Delta_1,\Delta_0\}$ ($L\ge0$), containing $r$ copies of $\Delta_1$ and $u$ copies of $\Delta_0$, the ordered product $X_L\cdots X_1$ satisfies $\|X_L\cdots X_1\|\le\theta^{r/2+u}\sqrt{\binom{J+r}{r}}\binom{J+u}{u}$ (182).
--
--   Differences from the source:
--   - generalization: H_S = (ℂ²)^{⊗s}, ancilla registers A_H, A_B of qubits with |0⟩ = |0…0⟩ → arbitrary finite index types ι, AH, AB with distinguished basis states oH, oB; reason: the argument never uses the qubit structure; the qubit registers are the instance ι = Bits s, AH = Bits a_H, AB = Bits a_B
--   - encoding: δ = t/J, a time step (t ≥ 0) → a real parameter δ ≥ 0; reason: every δ ≥ 0 is t/J for t = Jδ ≥ 0; the item states no bound on δ beyond the one printed
--   - encoding: the ordered product T = X_L ⋯ X_1 → wordProd of a word w : Fin L → Fin 3 (0 ↦ S_11(0), 1 ↦ Δ_1, 2 ↦ Δ_0; w 0 = X_1 acts first); r, u are the numbers of letters 1 and 2; θ^{r/2+u} a real power; reason: the paper's T is renamed: it is not the time T of Section 8
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Proposition A.2, p. 55

import Definitions.hex_49.hex_aa.Def_OptLindbladSim_PrivateBlock

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- Proposition A.2 (Bound for an ordered product), arXiv:2609.18757v2, p. 55: if `αδ ≤ 1/2`, every
ordered product `X_L ⋯ X_1` with `X_i ∈ {S_11(0), Δ_1, Δ_0}` containing `r` copies of `Δ_1` and `u`
copies of `Δ_0` has norm at most `θ^{r/2+u} √(binom(J+r, r)) binom(J+u, u)` (182). -/
theorem proposition_A_2 {AH AB ι : Type} [Fintype AH] [Fintype AB] [Fintype ι]
    [DecidableEq AH] [DecidableEq AB] [DecidableEq ι] {m : ℕ} (J : ℕ) (hJ : 1 ≤ J)
    (oH : AH) (oB : AB) (δ αH αB : ℝ) (hδ : 0 ≤ δ) (hαH : 0 < αH) (hαB : 0 < αB)
    (hαδ : alphaTot αH αB * δ ≤ 1 / 2)
    (H : Op ι) (L : Fin m → Op ι) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι))
    (hUH : IsHermBlockEnc oH αH UH H) (hUB : IsJumpEnc oB αB UB L)
    {len : ℕ} (w : Fin len → Fin 3) :
    spectral (wordProd J oH oB δ αH αB UH UB w) ≤
      thetaP (muP (kappa δ αH) (betaP δ αB)) ^
          (((Finset.univ.filter fun i => w i = 1).card : ℝ) / 2 +
            ((Finset.univ.filter fun i => w i = 2).card : ℝ)) *
        Real.sqrt (((J + (Finset.univ.filter fun i => w i = 1).card).choose
          (Finset.univ.filter fun i => w i = 1).card : ℕ) : ℝ) *
        (((J + (Finset.univ.filter fun i => w i = 2).card).choose
          (Finset.univ.filter fun i => w i = 2).card : ℕ) : ℝ) := by sorry

end OptLindbladSim
