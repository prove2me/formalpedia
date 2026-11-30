-- Prove2me | Theorems.hex_67.hex_e2.Thm_LocMassOrdND_isCompact_units_of
-- name    : LocMassOrdND.isCompact_units_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:51:48.320709+00:00
-- url     : https://prove2.me/theorems/67e29ee5-e1ae-58b5-a032-f2e2d6cd8a3a
-- title:
--   Loc Mass Ord ND: is Compact units of
-- statement:
--   The Loc Mass Ord ND construction uses the is Compact units of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/NonDeg.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/NonDeg.lean#L15-L21

import Definitions.hex_59.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_LatCpt
import Definitions.hex_cb.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_NonDeg
import Theorems.hex_95.hex_82.Thm_LocMassOrdSF_finDim_FE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdND
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain Topology Matrix Filter LocMassOrdLat LocMassOrdKv
open scoped TensorProduct Pointwise
attribute [local instance] LocMassOrdSF.finDim_FE LocMassOrdSF.isModTop_tens

theorem LocMassOrdND.isCompact_units_of {M : Type} [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    [T2Space M] {P : Set M} (hP : IsCompact P) :
    IsCompact {g : Mˣ | (g : M) ∈ P ∧ ((g⁻¹ : Mˣ) : M) ∈ P} := by sorry
