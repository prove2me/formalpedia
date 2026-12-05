-- Prove2me | Theorems.hex_81.hex_88.Thm_GlobalTheory_RealWeilF_MCont_continuous_comp_infPartF
-- name    : GlobalTheory.RealWeilF.MCont.continuous_comp_infPartF
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:12:37.385596+00:00
-- url     : https://prove2.me/theorems/818874f7-db8e-5f34-92b8-3ebeeae4767d
-- title:
--   MCont: continuous comp inf Part F
-- statement:
--   The MCont construction uses the continuous comp inf Part F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAdelicActionRealCoordinates.lean#L14-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAdelicActionRealCoordinates.lean#L14-L35

import Mathlib
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Definitions.hex_79.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAdelicActionRealCoordinates
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
noncomputable section
open GlobalTheory GlobalTheory.RealWeilF GlobalTheory.RealWeilF.MCont

theorem GlobalTheory.RealWeilF.MCont.continuous_comp_infPartF {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {τ : E →+* ℂ} {θ : Ainf F ⊗[F] E →+* ℂ} (h : IsInfEmbF τ θ) : Continuous (θ.comp (infPartF F E)) := by sorry
