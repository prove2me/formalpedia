-- Prove2me | Theorems.hex_ae.hex_ad.Thm_GlobalTheory_CompanionTheory_Hodge_Nerve_dNC_toMod
-- name    : GlobalTheory.CompanionTheory.Hodge.Nerve.dNC_toMod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:03.062486+00:00
-- url     : https://prove2.me/theorems/aeadf711-8954-5a74-9dd6-0db66750e210
-- title:
--   Nerve: d NC to Mod
-- statement:
--   The Nerve construction uses the d NC to Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CubeResApply.lean#L106-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CubeResApply.lean#L106-L106

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite Limits Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Nerve
variable {R : Type} [CommRing R]
variable {C : Type} [Category.{0} C]

theorem GlobalTheory.CompanionTheory.Hodge.Nerve.dNC_toMod (F : C ⥤ CommAlgCat.{0} R) (n : ℕ) : dNC (toMod F) n = MainStatements.Hodge.dn F n := by sorry
