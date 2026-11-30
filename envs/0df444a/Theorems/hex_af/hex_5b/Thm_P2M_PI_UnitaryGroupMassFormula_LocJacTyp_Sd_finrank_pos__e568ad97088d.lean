-- Prove2me | Theorems.hex_af.hex_5b.Thm_P2M_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_finrank_pos__e568ad97088d
-- name    : P2M_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_finrank_pos__e568ad97088d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T12:19:15.644338+00:00
-- url     : https://prove2.me/theorems/af5bc45c-025d-5266-bccd-5e65e5767de9
-- title:
--   P2 M PI Unitary Group Mass Formula Loc Jac Typ Sd finrank pos  e568ad97088d: P2 M PI Unitary Group Mass Formula Loc Jac Typ Sd finrank pos  e568ad97088d
-- statement:
--   The P2 M PI Unitary Group Mass Formula Loc Jac Typ Sd finrank pos  e568ad97088d construction uses the P2 M PI Unitary Group Mass Formula Loc Jac Typ Sd finrank pos  e568ad97088d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalJacobianType/ComponentsOfD1EqZero.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalJacobianType/ComponentsOfD1EqZero.lean#L26-L26

import Mathlib
import Definitions.hex_9a.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_ChiZeroRight
import Definitions.hex_0d.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_ComponentsOfD1EqZero
import Theorems.hex_b7.hex_86.Thm_PI_VolStabSW_locallyCompact_Fv
import Theorems.hex_ff.hex_7a.Thm_PI_VolStabSW_secondCountable_Fv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocJacTyp PI.UnitaryGroupMassFormula.LocJacTyp.Sd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain Topology Filter PI.LocJacTyp
open PI.VolStabSW.SdUniqW
open scoped TensorProduct
attribute [local instance] PI.VolStabSW.secondCountable_Fv PI.VolStabSW.locallyCompact_Fv finDim
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) (ψ : AddChar (AF F) ℂ)

theorem P2M_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_finrank_pos__e568ad97088d : 0 < Module.finrank F E := by sorry

alias «PI».«UnitaryGroupMassFormula».«LocJacTyp».«Sd».«finrank_pos'» := P2M_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_finrank_pos__e568ad97088d
