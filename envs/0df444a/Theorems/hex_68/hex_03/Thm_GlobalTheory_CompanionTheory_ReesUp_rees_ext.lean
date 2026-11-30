-- Prove2me | Theorems.hex_68.hex_03.Thm_GlobalTheory_CompanionTheory_ReesUp_rees_ext
-- name    : GlobalTheory.CompanionTheory.ReesUp.rees_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:11:29.370714+00:00
-- url     : https://prove2.me/theorems/68031a58-84e1-535e-b99e-ba1649afdfd7
-- title:
--   Rees Up: rees ext
-- statement:
--   The Rees Up construction uses the rees ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompShiftZero.lean#L125-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompShiftZero.lean#L125-L126

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReesUp
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} (Φ : Flt F)

theorem GlobalTheory.CompanionTheory.ReesUp.rees_ext {T : C} {x y : Φ.rees.obj T} (h : ∀ r, (cv Φ x r).1 = (cv Φ y r).1) : x = y := by sorry
