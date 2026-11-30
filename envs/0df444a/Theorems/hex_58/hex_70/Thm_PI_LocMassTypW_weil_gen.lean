-- Prove2me | Theorems.hex_58.hex_70.Thm_PI_LocMassTypW_weil_gen
-- name    : PI.LocMassTypW.weil_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:44:29.285203+00:00
-- url     : https://prove2.me/theorems/587019ed-d1a3-5271-bb60-102e876a3e91
-- title:
--   Loc Mass Typ W: weil gen
-- statement:
--   The Loc Mass Typ W construction uses the weil gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/OmMeas.lean#L44-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/OmMeas.lean#L44-L100

import Definitions.hex_fa.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_ColumnAdditionFixesTranspose
import Definitions.hex_39.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_IsTopRingTens
import Definitions.hex_a7.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_RightKDef
import Definitions.hex_34.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_OmMeas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct

theorem PI.LocMassTypW.weil_gen {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F)) {a : ℕ}
    (X0 : Fin a → Fin n → E) (μG : Measure (HA (Fv F v) σ J))
    (μ' : Measure (stabT (Fv F v) σ J X0)) (ν : Measure (TupV (E := E) v n a))
    (hc : IsCompatLoc σ J v X0 μG μ' ν) (C : Set (HA (Fv F v) σ J)) (hCm : MeasurableSet C)
    (D : Set (stabT (Fv F v) σ J X0)) (hDm : MeasurableSet D)
    (hCD : ∀ c ∈ C, ∀ h : stabT (Fv F v) σ J X0, c * (h : HA (Fv F v) σ J) ∈ C ↔ h ∈ D)
    (hAm : MeasurableSet ((fun c : HA (Fv F v) σ J => c • ratTup (F := F) (Fv F v) X0) '' C)) :
    ν ((fun c : HA (Fv F v) σ J => c • ratTup (F := F) (Fv F v) X0) '' C) * μ' D = μG C := by sorry
