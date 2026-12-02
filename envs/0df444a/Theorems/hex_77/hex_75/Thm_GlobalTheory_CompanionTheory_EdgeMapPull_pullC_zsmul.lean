-- Prove2me | Theorems.hex_77.hex_75.Thm_GlobalTheory_CompanionTheory_EdgeMapPull_pullC_zsmul
-- name    : GlobalTheory.CompanionTheory.EdgeMapPull.pullC_zsmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:27:21.781687+00:00
-- url     : https://prove2.me/theorems/77750aaa-e2ae-54cd-b805-da92167cdca5
-- title:
--   Edge Map Pull: pull C zsmul
-- statement:
--   The Edge Map Pull construction uses the pull C zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullCZsmul.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullCZsmul.lean#L33-L35

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_25.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullCZsmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EdgeMapPull
universe w w' w₁ w₁' u v u' v'
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'}
  {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w'} R} {F' : C' ⥤ ModuleCat.{w₁'} R'}
  {T : Res.{w} F} {T' : Res.{w₁} F'} {m : Mor F F' σ}

theorem GlobalTheory.CompanionTheory.EdgeMapPull.pullC_zsmul (n : ResMor T T' m) (s k : ℕ) (c : ℤ) (x : Cn (T.K s) k) :
    n.pullC s k (c • x) = c • n.pullC s k x := by sorry
