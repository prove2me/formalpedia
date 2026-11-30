-- Prove2me | Theorems.hex_a6.hex_01.Thm_PI_LocMassTypU_boxS_add
-- name    : PI.LocMassTypU.boxS_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:47:36.725642+00:00
-- url     : https://prove2.me/theorems/a6011f8c-ad9c-5e1b-9b91-53c4e7a378d2
-- title:
--   Loc Mass Typ U: box S add
-- statement:
--   The Loc Mass Typ U construction uses the box S add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/UnitaryLocalMassIdentity.lean#L118-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/UnitaryLocalMassIdentity.lean#L118-L121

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

theorem PI.LocMassTypU.boxS_add {r : ℕ} {c : UIdx r → Fv F v} {x y : UIdx r → Fv F v ⊗[F] E}
    (hx : x ∈ boxS v c) (hy : y ∈ boxS v c) : x + y ∈ boxS v c := by sorry
