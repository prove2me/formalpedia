-- Prove2me | Theorems.hex_c3.hex_70.Thm_MassDataMassesW_SplitW_continuous_haMap
-- name    : MassDataMassesW.SplitW.continuous_haMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:54:24.640164+00:00
-- url     : https://prove2.me/theorems/c37098db-6d94-503b-9008-83f43af79f68
-- title:
--   Split W: continuous ha Map
-- statement:
--   The Split W construction uses the continuous ha Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SplitG.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SplitG.lean#L17-L29

import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul
import Definitions.hex_9a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SplitG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW MassDataMassesW.SplitW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem MassDataMassesW.SplitW.continuous_haMap {R R' : Type} [CommRing R] [Algebra F R] [TopologicalSpace R] [CommRing R']
    [Algebra F R'] [TopologicalSpace R'] (φ : R →ₐ[F] R') (hφ : Continuous (tensMap (E := E) φ)) :
    Continuous (haMap σ J φ) := by sorry
