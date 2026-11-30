-- Prove2me | Theorems.hex_c5.hex_00.Thm_GlobalTheory_SplitStd_vecMul_pGL_inv
-- name    : GlobalTheory.SplitStd.vecMul_pGL_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:43:03.589656+00:00
-- url     : https://prove2.me/theorems/c500fec7-74e3-5ce9-a173-9fdc93dfb1c4
-- title:
--   Split Std: vec Mul p GL inv
-- statement:
--   The Split Std construction uses the vec Mul p GL inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExistsGLSplitSeqStandardOfStableRangeLe.lean#L128-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExistsGLSplitSeqStandardOfStableRangeLe.lean#L128-L135

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_06.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsGLMovingUnimodularPairToLastBasis
import Definitions.hex_74.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsGLSplitSeqStandardOfStableRangeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
open GlobalTheory GlobalTheory.SplitStd
variable {R : Type} [CommRing R]

theorem GlobalTheory.SplitStd.vecMul_pGL_inv {n : ℕ} (π : Equiv.Perm (Fin n)) (a : Fin n) :
    Pi.single a 1 ᵥ* (((pGL π)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = Pi.single (π a) 1 := by sorry
