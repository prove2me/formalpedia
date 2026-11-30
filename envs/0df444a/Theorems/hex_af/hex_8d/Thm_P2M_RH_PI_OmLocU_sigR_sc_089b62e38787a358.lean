-- Prove2me | Theorems.hex_af.hex_8d.Thm_P2M_RH_PI_OmLocU_sigR_sc_089b62e38787a358
-- name    : P2M_RH_PI_OmLocU_sigR_sc_089b62e38787a358
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:15:29.575047+00:00
-- url     : https://prove2.me/theorems/af8d2731-e9a7-4581-afd3-cf313acccea3
-- title:
--   P2 M RH PI Om Loc U sig R sc 089b62e38787a358: P2 M RH PI Om Loc U sig R sc 089b62e38787a358
-- statement:
--   The P2 M RH PI Om Loc U sig R sc 089b62e38787a358 construction uses the P2 M RH PI Om Loc U sig R sc 089b62e38787a358 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/CrossMSmulRight.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/CrossMSmulRight.lean#L90-L93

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

theorem P2M_RH_PI_OmLocU_sigR_sc_089b62e38787a358 (r : Fv F v) : sigR (Fv F v) σ (sc (E := E) v r) = sc (E := E) v r := by sorry

alias «PI».«OmLocU».«sigR_sc» := P2M_RH_PI_OmLocU_sigR_sc_089b62e38787a358
