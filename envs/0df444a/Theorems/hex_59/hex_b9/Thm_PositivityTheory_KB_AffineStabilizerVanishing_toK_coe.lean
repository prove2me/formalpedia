-- Prove2me | Theorems.hex_59.hex_b9.Thm_PositivityTheory_KB_AffineStabilizerVanishing_toK_coe
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.toK_coe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:16:42.567764+00:00
-- url     : https://prove2.me/theorems/59b98d7b-3c73-5a79-91e7-3db81b4d9090
-- title:
--   Affine Stabilizer Vanishing: to K coe
-- statement:
--   The Affine Stabilizer Vanishing construction uses the to K coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/PermMatrixMulApply.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/PermMatrixMulApply.lean#L48-L50

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_97.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PermMatrixMulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L]

theorem PositivityTheory.KB.AffineStabilizerVanishing.toK_coe (N : ℕ) (γ : Gm L N) (i j : Fin N) :
    ((toK L N γ : GL (Fin N) L) : Matrix (Fin N) (Fin N) L) i j =
      algebraMap (𝓞 L) L ((γ : Matrix (Fin N) (Fin N) (𝓞 L)) i j) := by sorry
