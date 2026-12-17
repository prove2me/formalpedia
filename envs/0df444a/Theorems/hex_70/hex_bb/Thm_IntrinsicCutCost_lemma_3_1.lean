-- Prove2me | Theorems.hex_70.hex_bb.Thm_IntrinsicCutCost_lemma_3_1
-- name    : IntrinsicCutCost.lemma_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:21.167809+00:00
-- url     : https://prove2.me/theorems/70bbdbd8-c4d2-5ea8-bfcf-8869d0092de4
-- title:
--   Lemma 3.1: $\chi_U(S)$ is the minimum number of crossing generators
-- statement:
--   Let $S\subseteq\mathbb F_2^{2n}$ be a binary subspace (in the paper, the stabilizer space) and $Q=U\sqcup U^c$ a partition of the data qubits. A vector **crosses** the cut when its support meets both $U$ and $U^c$. Then
--
--   1. every finite generating family of $S$ contains at least $\chi_U(S)=\dim S-\dim S_U-\dim S_{U^c}$ crossing vectors, and
--   2. some basis of $S$ contains exactly $\chi_U(S)$ crossing vectors.
--
--   Thus $\chi_U(S)$ is the minimum number of generators with support on both sides, over all generating sets, attained among bases. No weight or incidence restriction is placed on the generators.
--
--   The lemma identifies the intrinsic cut cost with a count of crossing generators in a cut-adapted basis, which the attaining protocols of Theorem 3.8 measure.
--
--   Differences from the source:
--   - generalization: S the binary stabilizer space of a commuting Pauli group → S any subspace of F_2^{2n}; reason: the statement and its proof are pure linear algebra; the stabilizer space is a special case
--   - encoding: generating sets of S → finite generating families (repetitions allowed); reason: S is finite; the minimum over families equals the minimum over sets
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Lemma 3.1, p. 14

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer

namespace IntrinsicCutCost

open Matrix

open Classical in
/-- Lemma 3.1 (arXiv:2609.39705v2, p. 14): `χ_U(S)` is the minimum number of crossing generators
over all generating sets of `S`, and the minimum is attained by a basis. -/
theorem lemma_3_1 {D : Type} [Fintype D] [DecidableEq D]
    (S : Submodule (ZMod 2) (BinVec D)) (U : Finset D) :
    (∀ (ι : Type) [Fintype ι] (g : ι → BinVec D),
        Submodule.span (ZMod 2) (Set.range g) = S →
        chi S (U : Set D) ≤ (Finset.univ.filter fun i => Crosses (U : Set D) (g i)).card) ∧
    ∃ b : Fin (Module.finrank (ZMod 2) S) → BinVec D,
      LinearIndependent (ZMod 2) b ∧ Submodule.span (ZMod 2) (Set.range b) = S ∧
      (Finset.univ.filter fun i => Crosses (U : Set D) (b i)).card = chi S (U : Set D) := by sorry

end IntrinsicCutCost
