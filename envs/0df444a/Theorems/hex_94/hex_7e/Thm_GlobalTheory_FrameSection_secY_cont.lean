-- Prove2me | Theorems.hex_94.hex_7e.Thm_GlobalTheory_FrameSection_secY_cont
-- name    : GlobalTheory.FrameSection.secY_cont
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:06:19.468581+00:00
-- url     : https://prove2.me/theorems/947ebca5-64e2-56e9-8824-888bf44ec02e
-- title:
--   Frame Section: sec Y cont
-- statement:
--   The Frame Section construction uses the sec Y cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsContinuousFrameSection.lean#L254-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsContinuousFrameSection.lean#L254-L275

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

theorem GlobalTheory.FrameSection.secY_cont {z z' : Fin (2 * r + k + 1) → ℂ} (ν' : Fin (2 * r + k + 1) → ℂ) (hT : 0 < Tz k r z)
    (hT' : 0 < Tz k r z') (π : Equiv.Perm (Fin (r + 1))) (s : ℝ) (i : (Fin r ⊕ Fin r) ⊕ Fin 2) :
    ContinuousOn (fun d0 => YB π (secDiag k r z z' π d0) z' ν' s (secKappa k r z z' π d0) i)
      {c | ∀ a, c a ≠ 0} := by sorry
