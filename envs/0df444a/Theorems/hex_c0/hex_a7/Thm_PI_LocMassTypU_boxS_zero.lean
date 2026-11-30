-- Prove2me | Theorems.hex_c0.hex_a7.Thm_PI_LocMassTypU_boxS_zero
-- name    : PI.LocMassTypU.boxS_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:45:15.300327+00:00
-- url     : https://prove2.me/theorems/c0a73cf0-dab1-5948-9b79-3164bc88891d
-- title:
--   Loc Mass Typ U: box S zero
-- statement:
--   The Loc Mass Typ U construction uses the box S zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/UnitaryLocalMassIdentity.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/UnitaryLocalMassIdentity.lean#L114-L116

import Definitions.hex_47.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_Development
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol MeasureTheory NumberField IsDedekindDomain
  Topology
open scoped TensorProduct
open PI.LocMassTypW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
variable {v}

theorem PI.LocMassTypU.boxS_zero {r : ℕ} (c : UIdx r → Fv F v) : (0 : UIdx r → Fv F v ⊗[F] E) ∈ boxS v c := by sorry
