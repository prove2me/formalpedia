-- Prove2me | Theorems.hex_6e.hex_6f.Thm_PositivityTheory_KB_SpectralGap_GlueM_det_dg_ne
-- name    : PositivityTheory.KB.SpectralGap.GlueM.det_dg_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:18:58.915506+00:00
-- url     : https://prove2.me/theorems/6e6fbae0-5e3e-50d8-9657-1c01b85574a6
-- title:
--   Glue M: det dg ne
-- statement:
--   The Glue M construction uses the det dg ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PGlueM.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PGlueM.lean#L49-L54

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_63.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGlueM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.GlueM
variable (L : Type) [Field L] [NumberField L] (N : ℕ)

theorem PositivityTheory.KB.SpectralGap.GlueM.det_dg_ne (π : 𝓞 L) (hπ : π ≠ 0) (r : ℕ) : (dg L N π r).det ≠ 0 := by sorry
