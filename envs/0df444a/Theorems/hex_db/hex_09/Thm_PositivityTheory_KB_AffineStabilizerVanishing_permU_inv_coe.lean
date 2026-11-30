-- Prove2me | Theorems.hex_db.hex_09.Thm_PositivityTheory_KB_AffineStabilizerVanishing_permU_inv_coe
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.permU_inv_coe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:18:25.166132+00:00
-- url     : https://prove2.me/theorems/db09cf60-dd89-5c56-8b19-66490f50a407
-- title:
--   Affine Stabilizer Vanishing: perm U inv coe
-- statement:
--   The Affine Stabilizer Vanishing construction uses the perm U inv coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/PermMatrixMulApply.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/PermMatrixMulApply.lean#L36-L36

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
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

theorem PositivityTheory.KB.AffineStabilizerVanishing.permU_inv_coe (σ : Equiv.Perm n) : (((permU σ)⁻¹ : GL n R) : Matrix n n R) = σ⁻¹.permMatrix R := by sorry
