-- Prove2me | Theorems.hex_5b.hex_ba.Thm_PositivityTheory_KB_AffineStabilizerVanishing_span_isMaximal
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.span_isMaximal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:16:41.315195+00:00
-- url     : https://prove2.me/theorems/5bbadec7-0e3e-5a98-b6a4-3c28265224f4
-- title:
--   Affine Stabilizer Vanishing: span is Maximal
-- statement:
--   The Affine Stabilizer Vanishing construction uses the span is Maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/PermMatrixMulApply.lean#L130-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/PermMatrixMulApply.lean#L130-L133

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

theorem PositivityTheory.KB.AffineStabilizerVanishing.span_isMaximal {π : 𝓞 L} (hπ : Prime π) : (Ideal.span {π} : Ideal (𝓞 L)).IsMaximal := by sorry
