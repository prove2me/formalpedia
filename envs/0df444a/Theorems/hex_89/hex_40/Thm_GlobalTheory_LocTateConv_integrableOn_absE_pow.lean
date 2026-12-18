-- Prove2me | Theorems.hex_89.hex_40.Thm_GlobalTheory_LocTateConv_integrableOn_absE_pow
-- name    : GlobalTheory.LocTateConv.integrableOn_absE_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:27:10.370749+00:00
-- url     : https://prove2.me/theorems/89402a22-f731-5d4e-91ee-fade36e2a089
-- title:
--   Loc Tate Conv: integrable On abs E pow
-- statement:
--   The Loc Tate Conv construction uses the integrable On abs E pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdelePowerIntegrableCompact.lean#L154-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdelePowerIntegrableCompact.lean#L154-L217

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_27.hex_98.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarMapLinearScalingByDeterminant
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedFiniteMapsRestriction
import Definitions.hex_c4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelePowerIntegrableCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LocTateConv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LocTateConv.integrableOn_absE_pow (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F)
    (μ : Measure (idelesAt E (evFin F v))) (hμ : μ.IsHaarMeasure) (C : Set (Fv F v ⊗[F] E)) (hC : IsCompact C)
    (z : ℕ) (hz : 1 ≤ z) : IntegrableOn (fun l : idelesAt E (evFin F v) => ((absE F E l.1 : ℝ)) ^ z)
      {l | ((GlobalTheory.Doubling.unitFin F E v l.1 : (Fv F v ⊗[F] E)ˣ) : Fv F v ⊗[F] E) ∈ C} μ := by sorry
