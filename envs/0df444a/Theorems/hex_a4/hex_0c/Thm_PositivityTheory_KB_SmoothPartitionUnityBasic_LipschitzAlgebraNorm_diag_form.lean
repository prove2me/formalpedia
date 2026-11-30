-- Prove2me | Theorems.hex_a4.hex_0c.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_LipschitzAlgebraNorm_diag_form
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm.diag_form
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:08.851425+00:00
-- url     : https://prove2.me/theorems/a40ca366-8d2c-5506-a2de-2610425dd3b9
-- title:
--   Lipschitz Algebra Norm: diag form
-- statement:
--   The Lipschitz Algebra Norm construction uses the diag form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/DiagForm.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/DiagForm.lean#L35-L40

import Mathlib
import Definitions.hex_cd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hadam
import Definitions.hex_0a.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_DiagForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm.diag_form {N : ℕ} (A M : Matrix (Fin N) (Fin N) ℂ) (a : Fin N) :
    (Aᴴ * M * A) a a = star (fun i => A i a) ⬝ᵥ (M *ᵥ fun i => A i a) := by sorry
