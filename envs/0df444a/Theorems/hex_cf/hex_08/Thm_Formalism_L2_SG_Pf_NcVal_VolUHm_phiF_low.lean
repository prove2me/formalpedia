-- Prove2me | Theorems.hex_cf.hex_08.Thm_Formalism_L2_SG_Pf_NcVal_VolUHm_phiF_low
-- name    : Formalism.L2.SG.Pf.NcVal.VolUHm.phiF_low
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:45:27.003386+00:00
-- url     : https://prove2.me/theorems/cf08dde4-2437-5fef-bd89-8ffdf80e95fd
-- title:
--   Vol UHm: phi F low
-- statement:
--   The Vol UHm construction uses the phi F low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolUHerm.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolUHerm.lean#L63-L65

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

theorem Formalism.L2.SG.Pf.NcVal.VolUHm.phiF_low (Y : Fin (r + 1) × Fin (r + 1) → Fv F v ⊗[F] E) {i j : Fin (r + 1)} (h : ¬ i < j) :
    phiF σ v r Y (i, j) = Y (i, j) := by sorry
