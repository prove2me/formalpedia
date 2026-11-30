-- Prove2me | Theorems.hex_95.hex_d4.Thm_GlobalTheory_FrameSection_secDiag_cont
-- name    : GlobalTheory.FrameSection.secDiag_cont
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:45:15.817451+00:00
-- url     : https://prove2.me/theorems/95d44547-5343-5d7c-9394-dbf0c9927e22
-- title:
--   Frame Section: sec Diag cont
-- statement:
--   The Frame Section construction uses the sec Diag cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsContinuousFrameSection.lean#L230-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsContinuousFrameSection.lean#L230-L233

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_c4.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensityConstantOfParts
import Definitions.hex_da.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsContinuousFrameSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
noncomputable section
open GlobalTheory GlobalTheory.FrameSection
variable {k r : ℕ}

theorem GlobalTheory.FrameSection.secDiag_cont (z z' : Fin (2 * r + k + 1) → ℂ) (π : Equiv.Perm (Fin (r + 1))) (b : Fin (r + 1)) :
    Continuous fun d0 => secDiag k r z z' π d0 b := by sorry
