-- Prove2me | Theorems.hex_6e.hex_b3.Thm_PermanentRollout_exists_sourceTreeBlock_slicedGradient
-- name    : PermanentRollout.exists_sourceTreeBlock_slicedGradient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:41.318807+00:00
-- url     : https://prove2.me/theorems/6eb3b998-c452-45d9-aae1-3782cb11fd08
-- title:
--   PermanentRollout.exists_sourceTreeBlock_slicedGradient
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators
noncomputable section

theorem PermanentRollout.exists_sourceTreeBlock_slicedGradient
    {n d : ℕ} (hd : 3 ≤ d)
    (hn : 6 * blockWidth d ≤ n)
    (hscale : 4 * powerSumParameter d ≤
      blockWidth d * blockColumns n d)
    (tree : BlockTree (Fin (blockCount n d)))
    (hnodup : tree.leafList.Nodup)
    (hleaves : tree.leaves = Finset.univ) :
    ∃ (W : (Fin (sliceRank n d) → ℂ) →ₗ[ℂ]
          (Fin (blockVariables n d) → ℂ))
      (A : (Fin (blockVariables n d) → ℂ) →ₗ[ℂ]
          (Fin (sliceRank n d) → ℂ)),
      Function.Injective W ∧
      (∀ i : Fin (sliceRank n d),
        (slicedGradientPolynomial
          (sourceSeparatedBlockMinorSum n d
            (sourceTreeBlockWeight (blockCount n d) d tree)) W A i).IsHomogeneous
              (d - 1)) ∧
      (∀ u : Fin (sliceRank n d) → ℂ,
        (∀ i : Fin (sliceRank n d),
          MvPolynomial.eval u
            (slicedGradientPolynomial
              (sourceSeparatedBlockMinorSum n d
                (sourceTreeBlockWeight (blockCount n d) d tree)) W A i) = 0) ↔
                  u = 0) := by sorry
