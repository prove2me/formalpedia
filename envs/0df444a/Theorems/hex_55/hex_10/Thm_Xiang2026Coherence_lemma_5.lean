-- Prove2me | Theorems.hex_55.hex_10.Thm_Xiang2026Coherence_lemma_5
-- name    : Xiang2026Coherence.lemma_5
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:02:28.166192+00:00
-- url     : https://prove2.me/theorems/55108ea9-27dd-53ff-88da-9ed89adb0c3f
-- title:
--   Lemma 5 (eq. 23): the m-branch witness formula
-- statement:
--   For a mixture with weights summing to 1, C = (1/2)|Σ_{j,k} γ_j γ_k (P_j - M_{jk})| with biases r_j = 2x_j - 1.
-- source:
--   Y. Xiang, The single-particle coherence witness in networks: exact classical bound and product-branch hierarchy, arXiv:2612.15921 (2026), Lemma 5, eq. (23)

import Definitions.hex_36.hex_69.Def_Xiang2026Coherence_Defs
import Mathlib

namespace Xiang2026Coherence

open Finset

theorem lemma_5 (n m : ℕ) (γ : Fin m → ℝ) (hγ : ∑ j, γ j = 1) (x : Fin m → Fin n → ℝ) :
    C n (mixDist γ x) = (1 / 2) * |∑ j, ∑ k, γ j * γ k *
      (Pbr (fun j i => 2 * x j i - 1) j - Mbr (fun j i => 2 * x j i - 1) j k)| := by
  sorry

end Xiang2026Coherence
