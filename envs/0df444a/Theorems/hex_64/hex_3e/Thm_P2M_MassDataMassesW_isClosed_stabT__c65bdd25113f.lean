-- Prove2me | Theorems.hex_64.hex_3e.Thm_P2M_MassDataMassesW_isClosed_stabT__c65bdd25113f
-- name    : P2M_MassDataMassesW_isClosed_stabT__c65bdd25113f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:46:20.804643+00:00
-- url     : https://prove2.me/theorems/643ee544-d1da-4b0c-91a3-123a7ad67492
-- title:
--   P2 M Mass Data Masses W is Closed stab T  c65bdd25113f: P2 M Mass Data Masses W is Closed stab T  c65bdd25113f
-- statement:
--   The P2 M Mass Data Masses W is Closed stab T  c65bdd25113f construction uses the P2 M Mass Data Masses W is Closed stab T  c65bdd25113f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MeasurePrjFPreimage.lean#L167-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MeasurePrjFPreimage.lean#L167-L186

import Mathlib
import Definitions.hex_d6.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_BcTensMapInclR
import Definitions.hex_4c.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoAF
import Definitions.hex_a6.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MeasurePrjFPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Set
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal Pointwise Matrix
open MassDataMassesW
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (P : Frame E n r)
variable [FiniteDimensional F E]

theorem P2M_MassDataMassesW_isClosed_stabT__c65bdd25113f (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
    [LocallyCompactSpace R] [T2Space R] {a : ℕ} (X0 : Fin a → Fin n → E) :
    IsClosed ((stabT R σ J X0 : Subgroup (HA R σ J)) : Set (HA R σ J)) := by sorry

alias «MassDataMassesW».«isClosed_stabT'» := P2M_MassDataMassesW_isClosed_stabT__c65bdd25113f
