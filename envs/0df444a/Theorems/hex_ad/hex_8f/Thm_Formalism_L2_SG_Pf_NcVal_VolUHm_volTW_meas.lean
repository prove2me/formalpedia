-- Prove2me | Theorems.hex_ad.hex_8f.Thm_Formalism_L2_SG_Pf_NcVal_VolUHm_volTW_meas
-- name    : Formalism.L2.SG.Pf.NcVal.VolUHm.volTW_meas
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:08:18.272154+00:00
-- url     : https://prove2.me/theorems/ad8f87cc-3113-5d01-8cbb-e5a20c5f017a
-- title:
--   Vol UHm: vol TW meas
-- statement:
--   The Vol UHm construction uses the vol TW meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolUHerm.lean#L169-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolUHerm.lean#L169-L182

import Mathlib
import Definitions.hex_66.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTyp
import Definitions.hex_05.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUHerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.VolUHm
open Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain
open scoped ENNReal TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F))
variable (r : ℕ)

theorem Formalism.L2.SG.Pf.NcVal.VolUHm.volTW_meas (hinv : ∀ y, σ (σ y) = y) (μ : Measure (Fin (r + 1) × Fin (r + 1) → Fv F v ⊗[F] E))
    [μ.IsAddHaarMeasure] (hK : μ (VolTO (E := E) v (Fin (r + 1) × Fin (r + 1))) = 1) (g : ℕ)
    (c : Matrix (Fin (r + 1)) (Fin (r + 1)) (Fv F v ⊗[F] E)) (hc : VolTHermInt σ v r c) :
    μ (VolTW σ v g r c) = μ (hermBox σ v g r c) := by sorry
