-- Prove2me | Theorems.hex_af.hex_0c.Thm_PI_LocMassTypW_congL_trans
-- name    : PI.LocMassTypW.congL_trans
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:20:52.205871+00:00
-- url     : https://prove2.me/theorems/af0cb99e-b4ec-5b6d-bde8-c00912ee6e7b
-- title:
--   Loc Mass Typ W: cong L trans
-- statement:
--   The Loc Mass Typ W construction uses the cong L trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/ColumnAdditionFixesTranspose.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/ColumnAdditionFixesTranspose.lean#L78-L82

import Definitions.hex_a6.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_StepW
import Definitions.hex_fa.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_ColumnAdditionFixesTranspose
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))
variable {σ J v Λ}

theorem PI.LocMassTypW.congL_trans {g : ℕ} {r : ℕ} {X Y Z : TupV (E := E) v n (r + 1)}
    (h1 : CongL (Λ := Λ) g X Y) (h2 : CongL (Λ := Λ) g Y Z) : CongL (Λ := Λ) g X Z := by sorry
