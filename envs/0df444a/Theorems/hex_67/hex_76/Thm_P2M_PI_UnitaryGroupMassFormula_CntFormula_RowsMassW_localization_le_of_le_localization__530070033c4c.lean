-- Prove2me | Theorems.hex_67.hex_76.Thm_P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_localization_le_of_le_localization__530070033c4c
-- name    : P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_localization_le_of_le_localization__530070033c4c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:54:58.749583+00:00
-- url     : https://prove2.me/theorems/67767576-6200-405c-ad8a-5fae43fdf343
-- title:
--   P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W localization le of le localization  530070033c4c: P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W localization le of le localizati
-- statement:
--   The P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W localization le of le localization  530070033c4c construction uses the P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W localization le of le localization  530070033c4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DifferentCoprimeSplit.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DifferentCoprimeSplit.lean#L30-L37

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

theorem P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_localization_le_of_le_localization__530070033c4c (p : Ideal (𝓞 E)) [p.IsPrime] {L L' : Submodule (𝓞 E) V} (h : L ≤ Formalism.HermitianLatticesTheory.localization₂ p L') :
    Formalism.HermitianLatticesTheory.localization₂ p L ≤ Formalism.HermitianLatticesTheory.localization₂ p L' := by sorry

alias «PI».«UnitaryGroupMassFormula».«CntFormula».«RowsMassW».«localization_le_of_le_localization'» := P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_localization_le_of_le_localization__530070033c4c
