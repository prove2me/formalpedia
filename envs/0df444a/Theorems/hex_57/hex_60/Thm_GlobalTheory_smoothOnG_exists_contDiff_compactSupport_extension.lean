-- Prove2me | Theorems.hex_57.hex_60.Thm_GlobalTheory_smoothOnG_exists_contDiff_compactSupport_extension
-- name    : GlobalTheory.smoothOnG_exists_contDiff_compactSupport_extension
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:39:44.393009+00:00
-- url     : https://prove2.me/theorems/57605667-3755-5069-a568-05a07dfc8a2f
-- title:
--   Global Theory: smooth On G exists cont Diff compact Support extension
-- statement:
--   The Global Theory construction uses the smooth On G exists cont Diff compact Support extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothOnGExistsContDiffCompactSupportExtension.lean#L11-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothOnGExistsContDiffCompactSupportExtension.lean#L11-L43

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_47.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtensionOfIsClosed
import Definitions.hex_4f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothOnGExistsContDiffCompactSupportExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open scoped InnerProductSpace ContDiff
open GlobalTheory

theorem GlobalTheory.smoothOnG_exists_contDiff_compactSupport_extension :
    ∀ (n : ℕ) (ε : Fin n → Bool) (β : Matrix (Fin n) (Fin n) ℂ → ℂ), SmoothOnG ε β →
      HasCompactSupport (fun g : UJ ε => β (umat g)) →
      ∃ F : (Fin n → Fin n → ℂ) → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
        ∀ g : UJ ε, β (umat g) = F (fun i j => umat g i j) := by sorry
