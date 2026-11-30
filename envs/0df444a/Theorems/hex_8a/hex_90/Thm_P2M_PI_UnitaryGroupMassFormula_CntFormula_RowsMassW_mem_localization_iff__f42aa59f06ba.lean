-- Prove2me | Theorems.hex_8a.hex_90.Thm_P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_mem_localization_iff__f42aa59f06ba
-- name    : P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_mem_localization_iff__f42aa59f06ba
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:23:07.272327+00:00
-- url     : https://prove2.me/theorems/8a908e7b-4907-52f2-82b8-8c69df563988
-- title:
--   P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W mem localization iff  f42aa59f06ba: P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W mem localization iff  f42aa59f06ba
-- statement:
--   The P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W mem localization iff  f42aa59f06ba construction uses the P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W mem localization iff  f42aa59f06ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DifferentCoprimeSplit.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DifferentCoprimeSplit.lean#L26-L28

import Mathlib
import Definitions.hex_b5.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnimodOneGenus
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_9b.hex_a7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemInvCoe
import Definitions.hex_ae.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentCoprimeSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E]
variable {V : Type} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]

theorem P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_mem_localization_iff__f42aa59f06ba (p : Ideal (𝓞 E)) [p.IsPrime] (L : Submodule (𝓞 E) V) (x : V) :
    x ∈ Formalism.HermitianLatticesTheory.localization₂ p L ↔ ∃ s : 𝓞 E, s ∉ p ∧ s • x ∈ L := by sorry

alias «PI».«UnitaryGroupMassFormula».«CntFormula».«RowsMassW».«mem_localization_iff'» := P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_mem_localization_iff__f42aa59f06ba
