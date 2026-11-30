-- Prove2me | Theorems.hex_b4.hex_13.Thm_MildHamilton_Main_perm_block_transfer
-- name    : MildHamilton.Main.perm_block_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:07:39.343253+00:00
-- url     : https://prove2.me/theorems/b413e8e5-f34d-5b79-b2a9-11f3996691af
-- title:
--   Images of fixed blocks under a uniform random permutation are uniform
-- statement:
--   Let $\Omega$ be a finite set and let $\sigma$ be a uniformly random permutation of $\Omega$.
--
--   1. For a fixed $I\subseteq\Omega$, the image $\sigma(I)$ is a uniformly random $|I|$-subset of $\Omega$. Hence, if a property of $|I|$-subsets has probability at most $x$ for a uniformly random $|I|$-subset, then it has probability at most $x$ for $\sigma(I)$.
--   2. For fixed disjoint $I,J\subseteq\Omega$ with $|I|=|J|$, the pair $(\sigma(I),\sigma(J))$ is a uniformly random ordered pair of disjoint $|I|$-subsets, and the same transfer of probability bounds holds.
--
--   This realises the uniformly random partition of $V(G)$ into blocks of prescribed sizes used in Part 1 of the proof of Theorem 1.3 (p. 12): every block, and every pair of blocks, is individually uniformly distributed, so the single-set and pair estimates (Lemma 2.2, hypergeometric concentration) apply to each of them and a union bound finishes.
--
--   **Formalization Note.** Probabilities are in multiplied counting form over `Finset.univ : Finset (Equiv.Perm Ω)`.
-- source:
--   Muyesser, Hamiltonicity of mildly pseudorandom regular graphs, STOC 2027 submission #233, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/233.pdf, Part 1 of the proof of Theorem 1.3, p. 12 (a uniformly random partition; each pair of layers is a uniformly random ordered pair of disjoint m-sets)

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly
import Definitions.hex_03.hex_19.Def_ExplicitExpanders_Attach_IsNDLambda

namespace MildHamilton.Main

open Classical in
/-- The image of a fixed set `I` (resp. of two fixed disjoint sets `I`, `J` of equal size) under a
uniformly random permutation is a uniformly random `|I|`-set (resp. a uniformly random ordered pair of
disjoint `|I|`-sets); so probability bounds transfer, in counting form. -/
theorem perm_block_transfer {α : Type*} [Fintype α] [DecidableEq α] :
    (∀ (I : Finset α) (P : Finset α → Prop) (x : ℝ),
      UniformProbLE (Finset.powersetCard I.card (Finset.univ : Finset α)) P x →
      UniformProbLE (Finset.univ : Finset (Equiv.Perm α)) (fun σ => P (I.map σ.toEmbedding)) x) ∧
    (∀ (I J : Finset α) (P : Finset α × Finset α → Prop) (x : ℝ), Disjoint I J → I.card = J.card →
      UniformProbLE
        (((Finset.powersetCard I.card (Finset.univ : Finset α)) ×ˢ
          (Finset.powersetCard I.card (Finset.univ : Finset α))).filter fun UW => Disjoint UW.1 UW.2) P x →
      UniformProbLE (Finset.univ : Finset (Equiv.Perm α))
        (fun σ => P (I.map σ.toEmbedding, J.map σ.toEmbedding)) x) := by sorry

end MildHamilton.Main
