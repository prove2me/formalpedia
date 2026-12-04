-- Prove2me | Theorems.hex_bf.hex_8b.Thm_GlobalTheory_CompanionTheory_WittIwasawa_halfProj_apply
-- name    : GlobalTheory.CompanionTheory.WittIwasawa.halfProj_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:04:06.989295+00:00
-- url     : https://prove2.me/theorems/bf8bd15f-f62e-5dcf-8573-08c999f3fdb2
-- title:
--   Witt Iwasawa: half Proj apply
-- statement:
--   The Witt Iwasawa construction uses the half Proj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L17-L18

import Mathlib
import Definitions.hex_b5.hex_da.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawa
import Definitions.hex_08.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPfLoc
import Definitions.hex_68.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WittIwasawa
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem GlobalTheory.CompanionTheory.WittIwasawa.halfProj_apply (T : V →ₗ[ℂ] V) (s : ℂ) (x : V) :
    halfProj T s x = (1 / 2 : ℂ) • (x + s • T x) := by sorry
