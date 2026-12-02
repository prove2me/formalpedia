-- Prove2me | Theorems.hex_77.hex_47.Thm_P2M_GlobalTheory_CompanionTheory_EdgeMapPull__C_pullC_fe5ca93f84c0
-- name    : P2M_GlobalTheory_CompanionTheory_EdgeMapPull__C_pullC_fe5ca93f84c0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:27:21.508009+00:00
-- url     : https://prove2.me/theorems/7747c0b1-a28d-5001-80af-d84cd3696401
-- title:
--   P2 M Global Theory Companion Theory Edge Map Pull  C pull C fe5ca93f84c0: P2 M Global Theory Companion Theory Edge Map Pull  C pull C fe5ca93f84c0
-- statement:
--   The P2 M Global Theory Companion Theory Edge Map Pull  C pull C fe5ca93f84c0 construction uses the P2 M Global Theory Companion Theory Edge Map Pull  C pull C fe5ca93f84c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullCZsmul.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullCZsmul.lean#L29-L31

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

theorem P2M_GlobalTheory_CompanionTheory_EdgeMapPull__C_pullC_fe5ca93f84c0 (n : ResMor T T' m) (k : ℕ) (z : Cn F k) :
    T'.ιC k (m.pullC k z) = n.pullC 0 k (T.ιC k z) := by sorry

alias «GlobalTheory».«CompanionTheory».«EdgeMapPull».«ιC_pullC» := P2M_GlobalTheory_CompanionTheory_EdgeMapPull__C_pullC_fe5ca93f84c0
