-- Prove2me | Theorems.hex_48.hex_f8.Thm_GlobalTheory_CompanionTheory_Cone_HU_subsingleton_of_obj
-- name    : GlobalTheory.CompanionTheory.Cone.HU_subsingleton_of_obj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:31.697238+00:00
-- url     : https://prove2.me/theorems/48f83bfe-5247-535e-81d9-6ce0a80fd7cb
-- title:
--   Cone: HU subsingleton of obj
-- statement:
--   The Cone construction uses the HU subsingleton of obj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThickeningGradedVanishNegative.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThickeningGradedVanishNegative.lean#L11-L21

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_d0.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningGradedVanishNegative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Cone
universe w v u

theorem GlobalTheory.CompanionTheory.Cone.HU_subsingleton_of_obj {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
    (F : C ⥤ ModuleCat.{w} R) (U : ObjectProperty C) (j : ℕ)
    (h : ∀ T : C, Subsingleton (F.obj T)) : Subsingleton (HU F U j) := by sorry
