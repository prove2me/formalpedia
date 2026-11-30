-- Prove2me | Theorems.hex_58.hex_ac.Thm_GlobalTheory_T_siegel_one_vector_measurable_of_compactSupport
-- name    : GlobalTheory.T.siegel_one_vector_measurable_of_compactSupport
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:32:53.073513+00:00
-- url     : https://prove2.me/theorems/58aca4d3-3a9a-5161-9eba-e41ca1708f72
-- title:
--   T: siegel one vector measurable of compact Support
-- statement:
--   The T construction uses the siegel one vector measurable of compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelOneVectorMeasurableOfCompactSupportStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelOneVectorMeasurableOfCompactSupportStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelOneVectorMeasurableOfCompactSupport
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_38.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelOneVectorMeasurableOfCompactSupportStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped TensorProduct ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegel_one_vector_measurable_of_compactSupport : GlobalTheory.GaussMean.OneVectorCc → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → SW1b2 F E σ M J := by sorry
