-- Prove2me | Theorems.hex_90.hex_38.Thm_CoherentQLDPC_lemma_16
-- name    : CoherentQLDPC.lemma_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:28.677387+00:00
-- url     : https://prove2.me/theorems/9038e83b-e84b-5b78-80ab-4e30af9026b5
-- title:
--   Lemma 16 — sub-distance clusters are corrected; nonzero terms have half their qubits in the error support
-- statement:
--   Let $d$ be at most the code distance, fix minimum-weight corrections $C_s$, let $R_s(Y)=V^\dagger C_s^\dagger\Pi_sY\Pi_sC_sV$, and for a local coherent error and $B\subseteq\Lambda$ let $S_{B,s}=S_B\cup\mathrm{supp}\,C_s$.
--
--   **Lemma 16.** For every $B\subseteq\Lambda$ and every $s\in\Sigma$:
--
--   1. if every connected component of $\Gamma[S_{B,s}]$ has fewer than $d$ vertices, then $R_s\circ F_B\circ\mathcal E$ is a scalar multiple of $\mathrm{id}_A$;
--   2. if $R_s\circ F_B\circ\mathcal E\neq0$, then every connected component $K$ of $\Gamma[S_{B,s}]$ satisfies
--   $$|K\cap S_B|\ge\frac{|K|}{2}.$$
--
--   Under minimum-weight decoding only configurations with a component of at least $d$ qubits act nontrivially, and each such component is at least half covered by the error.
--
--   Differences from the source:
--   - generalization: gates e^{−iηh} with 1 ≤ |supp h| ≤ r, supports pairwise disjoint within a layer → each location has a designated support S_α (nonempty, |S_α| ≤ r, pairwise disjoint within a layer) on which h_α is supported; H and S_B are built from the S_α; reason: taking S_α = supp h_α gives exactly the paper's class; the arguments use only the sets S_α
--   - generalization: d is the code distance → any d such that every Pauli of weight < d with trivial syndrome acts on the code space as a scalar; reason: the true distance satisfies this
--   - reading: C_s a fixed minimum-weight correction → every choice of minimum-weight corrections C_s; reason: the lemma holds for each choice
--   - encoding: |K ∩ S_B| ≥ |K|/2 → |K| ≤ 2|K ∩ S_B| in ℕ; reason: same inequality
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Lemma 16, eq. (C6), p. 16

import Mathlib
import Definitions.hex_d1.hex_7e.Def_CoherentQLDPC_MinWeight

open Matrix
open scoped ENNReal

namespace CoherentQLDPC

/-- **Lemma 16**, arXiv:2609.20537v1, p. 16. For minimum-weight corrections `C_s`, every `B ⊆ Λ`
and every `s ∈ Σ`, with `S_{B,s} = S_B ∪ supp C_s`: (1) if every connected component of
`Γ[S_{B,s}]` has fewer than `d` vertices (`d` at most the code distance), then `R_s ∘ F_B ∘ E` is a
scalar multiple of `id_A`; (2) if `R_s ∘ F_B ∘ E ≠ 0`, then every connected component `K` of
`Γ[S_{B,s}]` satisfies `|K ∩ S_B| ≥ |K|/2` (C6). -/
theorem lemma_16 {n D r d : ℕ} (C : StabilizerCode n) (hC : C.IsValid)
    (hd : C.DistanceAtLeast d) (c : Circuit n D r) (η : ℝ) (Cs : C.Syn → PauliWord n)
    (hCs : C.IsMWCorrection Cs) (B : Finset (Loc c.size)) (s : C.Syn) :
    (AllComponentsSmall C.checkGraph (C.suppBs c Cs B s) d →
        ∃ μ : ℂ, ∀ X, (C.mwBlock Cs s ∘ c.FB η B ∘ C.encode) X = μ • X) ∧
      (C.mwBlock Cs s ∘ c.FB η B ∘ C.encode ≠ 0 →
        ∀ K, IsComponentOf C.checkGraph (C.suppBs c Cs B s) K →
          K.card ≤ 2 * (K ∩ c.suppSet B).card) := by sorry

end CoherentQLDPC
