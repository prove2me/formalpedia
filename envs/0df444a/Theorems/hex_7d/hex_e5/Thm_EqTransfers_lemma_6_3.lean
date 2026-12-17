-- Prove2me | Theorems.hex_7d.hex_e5.Thm_EqTransfers_lemma_6_3
-- name    : EqTransfers.lemma_6_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:18:51.905577+00:00
-- url     : https://prove2.me/theorems/7de5aeb2-4ac5-51a2-a72a-dd7450009344
-- title:
--   Lemma 6.3 — Algorithm 1's estimate is unbiased for ∇_iSW(π^e) up to a per-player shift (corrected: shift gains d_i)
-- statement:
--   In a polymatrix game with a symmetric neighbour relation, let $\gamma\in(0,1]$, $\pi$ a profile and $\pi^e=(1-\gamma)\pi+\gamma\cdot\text{uniform}$. When $a\sim\pi^e$, for every player $i$ and $a_i\in A_i$,
--   $$\mathbb E_{a\sim\pi^e}[\tilde u_i(a_i)]=\frac{\partial SW(\pi^e)}{\partial\pi^e_i(a_i)}-c_i-d_i.$$
--   Here
--   $$c_i=\sum_{j\in N(i)}\sum_{a_j}\big(\min_{\hat a_i}U_{j,i}(a_j,\hat a_i)\big)\pi^e_j(a_j),\qquad d_i=\sum_{j\ne i}\sum_{k\in N(j)\setminus\{i\}}\sum_{a_j,a_k}U_{j,k}(a_j,a_k)\pi^e_j(a_j)\pi^e_k(a_k).$$
--   In Algorithm 1 this is $\mathbb E[\tilde u^{(t)}_i(a_i)\mid\pi^{(t)}]$.
--
--   Differences from the source:
--   - correction: E[ũ_i(a_i) | π^(t)] = ∂SW(π^e)/∂π^e_i(a_i) − c_i → … − c_i − d_i with d_i = Σ_{j≠i} Σ_{k∈N(j)∖{i}} E_{π^e}[U_{j,k}]; reason: the proof (p. 34) differentiates the pairwise polynomial Σ_j Σ_{k∈N(j)} U_{j,k} π_j π_k instead of (3.1), dropping d_i, a constant on player i's block; counterexample to the printed identity in DISPROOF.md (three players with one action each, edges 1–2, 2–3, U_{2,3} = U_{3,2} = 1/2: left side 0, printed right side 1). Lemma 6.3 is used only as “unbiased up to a scalar multiple of 1”, which the corrected identity gives
--   - reading: Section 6 polymatrix game with no stated convention on the neighbour relation → IsSymmetricNbr: j ∈ N(i) ↔ i ∈ N(j); reason: Algorithm 1 sends p̃_{j→i} only along j's own edges but player i sums p̃_{j→i} over j ∈ N(i), and the proofs of Lemmas 6.2–6.3 (pp. 33–34) use U_{j,i} for j ∈ N(i); Lemma B.1 and Appendix D take neighbourhoods of undirected graphs. Excluded: directed polymatrix games, each equivalent to a symmetric one by adding zero-utility edges
--   - reading: polymatrix neighbour sets N(i) (p. 6), not said to exclude i → IsPolymatrix requires i ∉ N(i); reason: U_{i,j} is the two-player game between i and a neighbour j (p. 6), so j ≠ i
--   - encoding: E[ũ^(t)_i(a_i) | π^(t)] for a timestep t → the one-step average Σ_s Π_k π^e_k(s_k) ũ_i(π, s)(a_i) for every profile π; reason: a^(t) is drawn from the product π^{e,(t)} given the past, so the conditional expectation is this average at π = π^(t)
--   - encoding: ∂SW(π^e)/∂π^e_i(a_i) → gradSW u (explore γ π) i a_i, the Fréchet derivative of (3.1); reason: the gradient of Lemma B.2
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Lemma 6.3, p. 18

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
import Definitions.hex_ca.hex_e2.Def_EqTransfers_PGA
import Definitions.hex_2e.hex_05.Def_EqTransfers_Algorithm1

namespace EqTransfers

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- **Lemma 6.3** (corrected: the per-player shift `c_i` gains the term
`∑_{j≠i} ∑_{k∈N(j)∖{i}} E_{π^e}[U_{j,k}]`) (Liu, Farina and Ozdaglar, Equilibrium with Internal
Transfers, arXiv:2606.20960v1, Lemma 6.3, p. 18). For any timestep `t`, player `i` and action
`a_i`, `E[ũ_i^(t)(a_i) | π^(t)] = ∂SW(π^{e,(t)})/∂π_i^{e,(t)}(a_i) − c_i^(t) − d_i^(t)`, with
`c_i^(t) = ∑_{j∈N(i)} ∑_{a_j∈A_j} (min_{â_i∈A_i} U_{j,i}(a_j, â_i)) π_j^{e,(t)}(a_j)` and
`d_i^(t) = ∑_{j≠i} ∑_{k∈N(j)∖{i}} ∑_{a_j, a_k} U_{j,k}(a_j, a_k) π_j^{e,(t)}(a_j) π_k^{e,(t)}(a_k)`.

**Formalization Note.** Since `a^(t)` is drawn from the product `π^{e,(t)}` given the past, the
conditional expectation given `π^(t) = π` is the one-step average
`∑_s (∏_k π^e_k(s_k)) ũ_i(π, s)(a_i)`; the statement is this identity for every profile `π` and
every `γ ∈ (0,1]`. Polymatrix game with a symmetric neighbour relation (the convention of
Section 6). `∂SW/∂π_i(a_i)` is the genuine gradient `gradSW` of the multilinear polynomial (3.1)
(the gradient of Lemma B.2), evaluated at the exploration profile.
Correction: the paper prints the shift `c_i` alone. Its proof (p. 34) differentiates the pairwise
polynomial `∑_j ∑_{k∈N(j)} U_{j,k} π_j π_k`, whose gradient is that of (3.1) minus `d_i` on
player `i`'s block. With `c_i` alone the identity fails (DISPROOF.md: three players with one
action each, edges 1–2 and 2–3, `U_{2,3} = U_{3,2} = 1/2`, `U_{1,2} = U_{2,1} = 0`: the left side
is `0`, the printed right side `1`). Lemma 6.3 is used only through "`ũ_i` is unbiased for
`∇_i SW(π^e)` minus a scalar multiple of `1`", which the corrected identity gives. -/
theorem lemma_6_3 (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
    (V : ∀ i j, S i → S j → ℝ) (hP : IsPolymatrix u nbr V) (hsym : IsSymmetricNbr nbr)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π)
    (i : Fin N) (a : S i) :
    ∑ s : (∀ j, S j), AGT.profileProb (explore γ π) s * estimate nbr V γ π s i a =
      gradSW u (explore γ π) i a -
        ∑ j ∈ nbr i, ∑ b : S j,
          (univ.inf' univ_nonempty (fun c : S i => V j i b c)) * explore γ π j b -
        ∑ j ∈ univ.erase i, ∑ k ∈ (nbr j).erase i, ∑ b : S j, ∑ b' : S k,
          V j k b b' * explore γ π j b * explore γ π k b' := by sorry

end EqTransfers
