-- Prove2me | Theorems.hex_6b.hex_d8.Thm_PI_OmLocU_hR_sum_smul_left
-- name    : PI.OmLocU.hR_sum_smul_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:26:23.495352+00:00
-- url     : https://prove2.me/theorems/6bd87f5a-2d62-53b0-a246-78eb165ea747
-- title:
--   Om Loc U: h R sum smul left
-- statement:
--   The Om Loc U construction uses the h R sum smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/HRSumSmulRight.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/HRSumSmulRight.lean#L63-L70

import Mathlib
import Definitions.hex_70.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CrossMSmulRight
import Definitions.hex_d6.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_HRSumSmulRight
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
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))

theorem PI.OmLocU.hR_sum_smul_left {a : ℕ} (y : Fin n → Fv F v ⊗[F] E) (c : Fin a → Fv F v ⊗[F] E)
    (x : Fin a → Fin n → Fv F v ⊗[F] E) :
    hR (Fv F v) σ J (∑ k, c k • x k) y = ∑ k, sigR (Fv F v) σ (c k) * hR (Fv F v) σ J (x k) y := by sorry
