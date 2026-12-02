-- Prove2me | Theorems.hex_65.hex_8a.Thm_SurrealSumMission_genetic_interpolants_linear
-- name    : SurrealSumMission_genetic_interpolants_linear
-- status  : Open
-- author  : @opfromthestart
-- created : 2026-12-01T20:16:49.893146+00:00
-- url     : https://prove2.me/theorems/658a4f76-80a0-51d4-82a1-ddcd7be2cccb
-- title:
--   Linearity of simplest interpolants (claim L)
-- statement:
--   Claim (L), in the paper's formalization path: if the canonical simplest interpolants of two families can be added and scaled by genetic functions at no larger birthday (level-preserving pointwise operations, already known at level 0 for addition in the paper), then those operations give the canonical interpolants of the pointwise sum and scaled family. This is the closure property that makes interpolants usable as a linear summation device.
-- source:
--   Formalization derived from the SurrealSum Lean project and surgenclass.tex.

import Mathlib
import Mathlib.SetTheory.Ordinal.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
import Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut
import Definitions.hex_ec.hex_92.Def_SurrealSumMission_SumOp
import Definitions.hex_54.hex_79.Def_SurrealSumMission_GeneticFunction
import Definitions.hex_04.hex_17.Def_SurrealSumMission_OrdinalLike

variable (F : Type*) [SurrealSumMission_SurrealLike F]

theorem SurrealSumMission_genetic_interpolants_linear
    (c : F) (f g : ℕ → F)
    (hf : ∃ i : SurrealSumMission_GeneticFunction F,
      SurrealSumMission_IsCanonicalInterpolant F i f)
    (hg : ∃ j : SurrealSumMission_GeneticFunction F,
      SurrealSumMission_IsCanonicalInterpolant F j g)
    (hadd : ∃ p : SurrealSumMission_GeneticFunction F,
      (∀ x : F, SurrealSumMission_PreGF.eval p ![x] =
        SurrealSumMission_PreGF.eval (Classical.choose hf) ![x] +
        SurrealSumMission_PreGF.eval (Classical.choose hg) ![x]) ∧
      SurrealSumMission_PreGF.birthday p ≤
        max (SurrealSumMission_PreGF.birthday (Classical.choose hf))
            (SurrealSumMission_PreGF.birthday (Classical.choose hg)))
    (hsmul : ∃ q : SurrealSumMission_GeneticFunction F,
      (∀ x : F, SurrealSumMission_PreGF.eval q ![x] =
        c * SurrealSumMission_PreGF.eval (Classical.choose hf) ![x]) ∧
      SurrealSumMission_PreGF.birthday q ≤
        SurrealSumMission_PreGF.birthday (Classical.choose hf)) :
    SurrealSumMission_IsCanonicalInterpolant F (Classical.choose hadd)
      (fun n => f n + g n) ∧
    SurrealSumMission_IsCanonicalInterpolant F (Classical.choose hsmul)
      (fun n => c * f n) := by sorry
