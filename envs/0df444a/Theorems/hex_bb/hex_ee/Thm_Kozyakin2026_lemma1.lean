-- Prove2me | Theorems.hex_bb.hex_ee.Thm_Kozyakin2026_lemma1
-- name    : Kozyakin2026.lemma1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:55:47.006297+00:00
-- url     : https://prove2.me/theorems/bbeee493-6850-5f3f-9422-f8ca582a7290
-- title:
--   Lemma 1: $\mathcal A^{\mathbb N}(C)$ is closed
-- statement:
--   For finite sets $\mathcal A,\mathcal B$, any norm and every $C$, the set of sequences $\{A_i\}\in\mathcal A^{\mathbb N}$ for which some $\{B_i\}\in\mathcal B^{\mathbb N}$ gives $\|A_iB_i\cdots A_1B_1\|\le C$ for all $i$ is closed in the product topology.
-- source:
--   V. Kozyakin, The problem of boundedness of matrix products with alternating factors from two sets of matrices revisited, arXiv:2611.40825v1 (2026), Lemma 1

import Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
import Mathlib

namespace Kozyakin2026

theorem lemma1 {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin M) 𝕜)) (ℬ : Set (Matrix (Fin M) (Fin N) 𝕜))
    (h𝒜 : 𝒜.Finite) (hℬ : ℬ.Finite) (nrm : Matrix (Fin N) (Fin N) 𝕜 → ℝ) (C : ℝ) :
    IsClosed (setAN 𝒜 ℬ nrm C) := by sorry

end Kozyakin2026
