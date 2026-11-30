-- Prove2me | Theorems.hex_b7.hex_8b.Thm_PI_LocMassTypW_kgv_conj
-- name    : PI.LocMassTypW.kgv_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:43:11.295176+00:00
-- url     : https://prove2.me/theorems/b78b7f0d-54ba-587c-9838-d369376d5496
-- title:
--   Loc Mass Typ W: kgv conj
-- statement:
--   The Loc Mass Typ W construction uses the kgv conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxStep.lean#L150-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxStep.lean#L150-L159

import Definitions.hex_6a.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxGrp
import Definitions.hex_0b.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxAbs
import Definitions.hex_39.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_IsTopRingTens
import Definitions.hex_61.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxStep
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
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
  {Λ : Set (Fin n → E)}

theorem PI.LocMassTypW.kgv_conj {g : ℕ} {s κ : HA (Fv F v) σ J} (hs : s ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v)
    (h : κ ∈ Formalism.L2.SG.TypedSets.Kgv σ J Λ g v) : s⁻¹ * κ * s ∈ Formalism.L2.SG.TypedSets.Kgv σ J Λ g v := by sorry
