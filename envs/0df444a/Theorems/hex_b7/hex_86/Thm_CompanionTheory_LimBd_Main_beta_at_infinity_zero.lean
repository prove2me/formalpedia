-- Prove2me | Theorems.hex_b7.hex_86.Thm_CompanionTheory_LimBd_Main_beta_at_infinity_zero
-- name    : CompanionTheory.LimBd.Main.beta_at_infinity_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T11:19:17.760787+00:00
-- url     : https://prove2.me/theorems/b786f7c0-be3d-4947-bc99-813f975b719b
-- title:
--   Main: beta at infinity zero
-- statement:
--   The Main construction uses the beta at infinity zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SchurLimitBounds/ZuckermanDuality/BetaAtInfinityZero.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SchurLimitBounds/ZuckermanDuality/BetaAtInfinityZero.lean#L13-L31

import Definitions.hex_82.hex_bd.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Letter
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_5e.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CapelliEigenvalues_HeckeMultiplication
import Definitions.hex_b5.hex_72.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_BetaAtInfinityZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.LimBd CompanionTheory.LimBd.Main
open Formalism.FourierDecayAlt PI.UpqRep Matrix CompanionTheory.LimBd.SchurHpk MeasureTheory
open scoped InnerProductSpace

theorem CompanionTheory.LimBd.Main.beta_at_infinity_zero : BetaInfZero := by sorry
