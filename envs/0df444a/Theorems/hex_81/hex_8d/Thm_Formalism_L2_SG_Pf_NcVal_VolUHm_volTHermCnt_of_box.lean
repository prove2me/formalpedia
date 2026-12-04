-- Prove2me | Theorems.hex_81.hex_8d.Thm_Formalism_L2_SG_Pf_NcVal_VolUHm_volTHermCnt_of_box
-- name    : Formalism.L2.SG.Pf.NcVal.VolUHm.volTHermCnt_of_box
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:08:07.289919+00:00
-- url     : https://prove2.me/theorems/818d2e58-3387-5b53-9d66-f3b4bf7fbb70
-- title:
--   Vol UHm: vol THerm Cnt of box
-- statement:
--   The Vol UHm construction uses the vol THerm Cnt of box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolUHerm.lean#L190-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolUHerm.lean#L190-L196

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
variable (ψ : AddChar (AF F) ℂ)

theorem Formalism.L2.SG.Pf.NcVal.VolUHm.volTHermCnt_of_box (hψ : IsCharAF F ψ) (hfin : Module.finrank F E = 2) (hann : VolUL.AnnAt (E := E) ψ v)
    (hd : absV v (dV v) = 1) (hinv : ∀ y, σ (σ y) = y) (g : ℕ) (hB : VolTHermBox σ v r ψ g) :
    VolTHermCnt σ ψ v g r := by sorry
