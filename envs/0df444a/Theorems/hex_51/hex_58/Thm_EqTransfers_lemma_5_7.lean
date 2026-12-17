-- Prove2me | Theorems.hex_51.hex_58.Thm_EqTransfers_lemma_5_7
-- name    : EqTransfers.lemma_5_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:01:21.724887+00:00
-- url     : https://prove2.me/theorems/5158b19c-5a2c-5d6a-9704-52d340a379e0
-- title:
--   Lemma 5.7 — SW is 2β-smooth with β = NA (corrected: gradient bound up to one constant per player block)
-- statement:
--   In a polymatrix game, let $\beta=NA$. For any profiles $\pi,\pi'$:
--
--   1. there are constants $c_1,\dots,c_N$ with $\big\|\nabla SW(\pi')-\nabla SW(\pi)-(c_i\mathbf 1)_i\big\|\le2\beta\|\pi'-\pi\|$;
--   2. $\big|SW(\pi')-SW(\pi)-\langle\nabla SW(\pi),\pi'-\pi\rangle\big|\le\beta\sum_i\|\pi'_i-\pi_i\|^2$.
--
--   All norms and inner products are Euclidean on $\times_i\mathbb R^{A_i}$, and $\nabla SW$ is the gradient of the polynomial (3.1) (Lemma B.2).
--
--   Differences from the source:
--   - correction: ‖∇SW(π′) − ∇SW(π)‖ ≤ 2β‖π′ − π‖ → ‖∇SW(π′) − ∇SW(π) − (c_i 1)_i‖ ≤ 2β‖π′ − π‖ for some constants c_i; reason: the proof (p. 30) differentiates the pairwise polynomial Σ_j Σ_{k∈N(j)} U_{j,k} π_j π_k, whose gradient differs from that of (3.1) (Lemma B.2) by the constant Σ_{j≠i} Σ_{k∈N(j)∖{i}} E_π[U_{j,k}] on block i; for the gradient of (3.1) the printed bound fails (DISPROOF.md: hub game, N = 20, two actions each, ratio 19^{3/2} ≈ 82.8 > 2NA = 80). Every later use pairs gradient differences with vectors whose blocks sum to zero or projects onto the simplices, where the constants vanish
--   - reading: polymatrix neighbour sets N(i) (p. 6), not said to exclude i → IsPolymatrix requires i ∉ N(i); reason: U_{i,j} is the two-player game between i and a neighbour j (p. 6), so j ≠ i
--   - encoding: ‖·‖, ⟨·,·⟩ on ×ℝ^{A_i} → eNorm, pInner, blockSqNorm (Euclidean on the concatenated vector); reason: the paper's default ℓ² norm (p. 5); Mathlib's sup norm is not used
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Lemma 5.7, p. 14

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic

namespace EqTransfers

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- **Lemma 5.7** (corrected: the gradient-difference bound holds up to one constant per
player block) (Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1,
Lemma 5.7, p. 14). The social welfare `SW` is `2β`-smooth on profiles, `β = NA`: for any
profiles `π, π'`, (1) there are constants `c_i` (one per player) with
`‖∇SW(π') − ∇SW(π) − (c_i 1)_i‖ ≤ 2β‖π' − π‖`, and (2)
`|SW(π') − SW(π) − ⟨∇SW(π), π' − π⟩| ≤ β ∑_i ‖π'_i − π_i‖²`.

**Formalization Note.** Polymatrix game (Section 5). Norms and inner products are Euclidean on
`×_i ℝ^{A_i}` (`eNorm`, `pInner`, `blockSqNorm`); `∇SW` is the genuine gradient `gradSW` of the
multilinear polynomial (3.1), the gradient of Lemma B.2; `A = maxActions S`.
Correction of clause (1): the paper prints `‖∇SW(π') − ∇SW(π)‖ ≤ 2β‖π' − π‖`. Its proof (p. 30)
computes `∂SW/∂π_i(a_i)` from the pairwise polynomial `∑_j ∑_{k∈N(j)} U_{j,k} π_j π_k`, whose
gradient differs from the gradient of (3.1) (Lemma B.2) by the constant
`∑_{j≠i} ∑_{k∈N(j)∖{i}} E_π[U_{j,k}]` on player `i`'s block. For the gradient of (3.1) the printed
bound fails (DISPROOF.md: a hub game with `N = 20`, two actions each, gives ratio `19^{3/2} > 80`);
it holds after removing one constant per block, which is all the later proofs use (they pair
gradient differences with vectors whose blocks sum to zero, or project onto the simplices). -/
theorem lemma_5_7 (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
    (V : ∀ i j, S i → S j → ℝ) (hP : IsPolymatrix u nbr V)
    (π π' : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π) (hπ' : AGT.IsMixedProfile π') :
    (∃ c : Fin N → ℝ,
      eNorm (gradSW u π' - gradSW u π - (fun i (_ : S i) => c i)) ≤
        2 * ((N : ℝ) * (maxActions S : ℝ)) * eNorm (π' - π)) ∧
      |socialWelfare u π' - socialWelfare u π - pInner (gradSW u π) (π' - π)| ≤
        ((N : ℝ) * (maxActions S : ℝ)) * ∑ i, blockSqNorm (π' i - π i) := by sorry

end EqTransfers
