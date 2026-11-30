-- Prove2me | Theorems.hex_53.hex_4a.Thm_GlobalTheory_T_exists_haarMeasure_unipotentRadical_covolume_one
-- name    : GlobalTheory.T.exists_haarMeasure_unipotentRadical_covolume_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:30:17.08799+00:00
-- url     : https://prove2.me/theorems/534ac6a6-a1d6-514b-b08a-ab8e799e737b
-- title:
--   T: exists haar Measure unipotent Radical covolume one
-- statement:
--   The T construction uses the exists haar Measure unipotent Radical covolume one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsHaarMeasureUnipotentRadicalCovolumeOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsHaarMeasureUnipotentRadicalCovolumeOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_61.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHaarMeasureUnipotentRadicalCovolumeOne
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_75.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHaarMeasureUnipotentRadicalCovolumeOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_haarMeasure_unipotentRadical_covolume_one : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (P : Frame E n r) (T : F), P.IsStd σ J T → ∃ μ : Measure (Nsub (AF F) σ J P), μ.IsHaarMeasure ∧ covol μ = 1 := by sorry
