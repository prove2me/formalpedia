-- Prove2me | Theorems.hex_bb.hex_9f.Thm_PermanentRollout_sourceTreeBlockMatrix_permanent_eq_separated
-- name    : PermanentRollout.sourceTreeBlockMatrix_permanent_eq_separated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:40.650338+00:00
-- url     : https://prove2.me/theorems/bb9f47d9-1bc1-4cbf-8817-002be297c37a
-- title:
--   PermanentRollout.sourceTreeBlockMatrix_permanent_eq_separated
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators

theorem PermanentRollout.sourceTreeBlockMatrix_permanent_eq_separated
    {R : Type*} [CommSemiring R] [Algebra ℂ R]
    (b t s d : ℕ) (hdpos : 0 < d) (hd : d ≤ t)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d)
    (tree : BlockTree (Fin b))
    (hnodup : tree.leafList.Nodup)
    (hleaves : tree.leaves = Finset.univ)
    (X : Matrix (Fin (b * t)) (Fin s) R) :
    rectangularPermanent
        (sourceBlockMatrix (b * t) s d X
          (fun row column =>
            algebraMap ℂ R
              (sourceTreeMatrix b t d hd ζ tree hnodup hleaves row column))) =
      (((s - d).factorial : ℕ) : R) *
        algebraMap ℂ R (((t - d).factorial : ℕ) : ℂ) *
        algebraMap ℂ R ((((t.factorial : ℕ) : ℂ) ^ (b - 1))) *
        ∑ h : Fin b,
          algebraMap ℂ R
              (subtreeCoefficient
                (((-1 : ℂ) ^ (d + 1)) * (2 : ℂ) ^ d) tree h) *
            sourceRowBlockMinorSum b t s d X h := by sorry
