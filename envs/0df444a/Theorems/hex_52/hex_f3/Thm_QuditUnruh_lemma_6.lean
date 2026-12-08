-- Prove2me | Theorems.hex_52.hex_f3.Thm_QuditUnruh_lemma_6
-- name    : QuditUnruh.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:34.000898+00:00
-- url     : https://prove2.me/theorems/52f385a8-da34-506b-b5e1-0f1449aab5ff
-- title:
--   Lemma 6 — the $k$-th block of the qudit Unruh channel is $p_k(z)$ times the $1\to k$ universal qudit cloner
-- statement:
--   For every $d\ge2$, $k\ge1$, $z\in[0,1)$ and every operator $\rho$ on $\mathbb C^d$, the $k$-photon block of the qudit Unruh channel's output is $p_k(z)$ times the output of the $1\to k$ universal qudit cloner:
--   $$\langle n|\mathcal N_{d,z}(\rho)|n'\rangle=p_k(z)\,\langle n|\mathrm{Cl}^{(d)}_{1\to k}(\rho)|n'\rangle\qquad(n,n'\in N(k)),$$
--   where the $k$-photon Fock state $|(n_1,\dots,n_d)\rangle$ is identified with the completely symmetric state $|\vec n\rangle$ (Remark 7). In particular, whenever $p_k(z)>0$ the normalized block $\rho\mapsto\Pi_k\mathcal N_{d,z}(\rho)\Pi_k/p_k(z)$ is the CPTP map $\mathrm{Cl}^{(d)}_{1\to k}$.
--
--   Differences from the source:
--   - reading: "is equivalent to a 1 → k universal qudit cloner" → equality of the two maps entrywise on the k-photon block, for every input, under the identification of |(n_1, …, n_d)⟩ with |n⃗⟩ (same label n ∈ N(k)); reason: Remark 7: "these channels represent the same completely positive trace-preserving (CPTP) map"; the printed proof compares spectra only, which is weaker than the claim
--   - generalization: "after normalization of the block" (division by its weight p_k(z)), for input states → block = p_k(z) · Cl_{1→k}(ρ), for every operator ρ; reason: covers z = 0, where p_k(0) = 0 for k ≥ 2 and the normalization is undefined; dividing by p_k(z) > 0 gives the printed statement, and states are a special case of operators
--   - encoding: the qudit Unruh channel of Definition 1 (two-mode squeezers (2) with acceleration r), acting on single-excitation inputs → the channel of the explicit isometry (3) (unruhV d z) from ℂ^d into the tensor product of Bob's and Eve's d-mode Fock spaces, basis Fin d → ℕ, with z = tanh² r ∈ [0,1); reason: Eq. (3) is the paper's own formula for the squeezers on single-excitation inputs (quoted from [3]); 1/cosh^{d+1} r = (1−z)^{(d+1)/2} and tanh^{k−1} r = z^{(k−1)/2}; r ≥ 0 ↔ z ∈ [0,1); same channel
-- source:
--   Jochym-O'Connor, Brádler, Wilde, Trade-off coding for universal qudit cloners motivated by the Unruh effect, arXiv:1103.0286v2, Lemma 6, p. 7

import Mathlib
import Definitions.hex_e0.hex_00.Def_QuditUnruh_Channel
import Definitions.hex_cc.hex_fa.Def_QuditUnruh_UnruhCloner

/-!
Jochym-O'Connor, Brádler, Wilde, arXiv:1103.0286v2, Lemma 6, p. 7:
"The k-th block of the qudit Unruh channel, after normalization of the block, is equivalent to a
1 → k universal qudit cloner."

Remark 7 (p. 8): the photonic Fock states of the k-th block "are in fact a representation of
completely symmetric states as defined in Definition 2", and the two channels "represent the
same completely positive trace-preserving (CPTP) map".

Formalization: the k-photon Fock state `|(n_1, …, n_d)⟩` and the completely symmetric state
`|n⃗⟩` carry the same label `n ∈ N(k)` (type `Occ d k`); the k-th block of `N_{d,z}(ρ)` (its
entries between k-photon states) equals `p_k(z)` times `Cl_{1→k}(ρ)`, for every input operator
`ρ`. Whenever `p_k(z) > 0` this says the normalized block is `Cl_{1→k}`; the product form also
covers `z = 0`, where `p_k(0) = 0` for `k ≥ 2`.
-/

namespace QuditUnruh

/-- **Lemma 6.** For `d ≥ 2`, `k ≥ 1` and `z ∈ [0, 1)`, the k-photon block of the qudit Unruh
channel's output is `p_k(z)` times the output of the `1 → k` universal qudit cloner:
`⟨n|N_{d,z}(ρ)|n'⟩ = p_k(z) ⟨n|Cl_{1→k}(ρ)|n'⟩` for all `n, n' ∈ N(k)` and every `ρ`. -/
theorem lemma_6 (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (n n' : Occ d k) :
    chanB (unruhV d z) ρ (n : Fin d → ℕ) (n' : Fin d → ℕ) =
      (pk d z k : ℂ) * chanB (clonerV d k) ρ n n' := by sorry

end QuditUnruh
