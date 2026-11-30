-- Prove2me | Theorems.hex_4d.hex_b2.Thm_GlobalTheory_GaussMean_OneVec_rapid_of_compact
-- name    : GlobalTheory.GaussMean.OneVec.rapid_of_compact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:58:17.883042+00:00
-- url     : https://prove2.me/theorems/4db262cd-c13e-4146-b985-d65b3ba4e014
-- title:
--   One Vec: rapid of compact
-- statement:
--   The One Vec construction uses the rapid of compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneVectorCcOfSiegelWeil.lean#L268-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneVectorCcOfSiegelWeil.lean#L268-L284

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.OneVec
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice

theorem GlobalTheory.GaussMean.OneVec.rapid_of_compact {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {d M n : ℕ} (b : Module.Basis (Fin d) F E) {Φ : (Fin n → Fin M → Ainf F ⊗[F] E) → ℂ}
    (hc : Continuous Φ) (hs : HasCompactSupport Φ) : RapidDecay b Φ := by sorry
