-- Prove2me | Theorems.hex_86.hex_1c.Thm_GlobalTheory_GaussMean_OneVec_hermGroup
-- name    : GlobalTheory.GaussMean.OneVec.hermGroup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:40:54.02467+00:00
-- url     : https://prove2.me/theorems/861c38fb-7fbb-53e5-a3e8-dd8f71960377
-- title:
--   One Vec: herm Group
-- statement:
--   The One Vec construction uses the herm Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneVectorCcOfSiegelWeil.lean#L286-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneVectorCcOfSiegelWeil.lean#L286-L299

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

theorem GlobalTheory.GaussMean.OneVec.hermGroup {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (R : Type) [CommRing R]
    [Algebra F R] [TopologicalSpace R] (n : ℕ) : IsTopologicalAddGroup (HermR R σ n) := by sorry
