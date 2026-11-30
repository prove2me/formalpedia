-- Prove2me | Theorems.hex_6c.hex_b0.Thm_PI_OmLocU_nearT_add
-- name    : PI.OmLocU.nearT_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:59:24.625058+00:00
-- url     : https://prove2.me/theorems/6cb0180d-8098-5901-be3d-01c849592bea
-- title:
--   Om Loc U: near T add
-- statement:
--   The Om Loc U construction uses the near T add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/HRAddSmul.lean#L77-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/HRAddSmul.lean#L77-L96

import Mathlib
import Definitions.hex_26.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OmAtComplZero
import Definitions.hex_31.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MeasureImageCosets
import Definitions.hex_14.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHI
import Definitions.hex_91.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_HRAddSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem PI.OmLocU.nearT_add {a : ℕ} (hSD : IsSDLoc σ J v Λ) {ϖ : Fv F v} (hϖ : IsUnif v ϖ)
    (T : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) (X Z : TupV (E := E) v n a)
    (hX : X ∈ LamT v Λ a) (hZ : Z ∈ LamT v Λ a) (hN : X ∈ NearT v σ J ϖ T) :
    X + sc (E := E) v ϖ • Z ∈ NearT v σ J ϖ T := by sorry
