-- Prove2me | Theorems.hex_66.hex_90.Thm_PI_OmLocU_crossM_smul_right
-- name    : PI.OmLocU.crossM_smul_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:10:05.175145+00:00
-- url     : https://prove2.me/theorems/66900e53-3459-51ec-bf1a-d89c6f7528de
-- title:
--   Om Loc U: cross M smul right
-- statement:
--   The Om Loc U construction uses the cross M smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/CrossMSmulRight.lean#L199-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/CrossMSmulRight.lean#L199-L206

import Mathlib
import Definitions.hex_61.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IsCompactSpanRange
import Definitions.hex_70.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CrossMSmulRight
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory Topology
  Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))

theorem PI.OmLocU.crossM_smul_right {a : ℕ} (t : Fv F v) (x W : TupV (E := E) v n a) (i j : Fin a) :
    crossM σ J x (t • W) i j = sc (E := E) v t * crossM σ J x W i j := by sorry
