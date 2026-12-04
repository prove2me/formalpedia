-- Prove2me | Theorems.hex_a2.hex_f9.Thm_P2M_GlobalTheory_CompanionTheory_CechDelta_terminalEquiv___d6eb47eef72b
-- name    : P2M_GlobalTheory_CompanionTheory_CechDelta_terminalEquiv___d6eb47eef72b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:16:56.935675+00:00
-- url     : https://prove2.me/theorems/a2f91a49-f33c-5a50-b6aa-ce12171a9c33
-- title:
--   P2 M Global Theory Companion Theory Cech Delta terminal Equiv   d6eb47eef72b: P2 M Global Theory Companion Theory Cech Delta terminal Equiv   d6eb47eef72b
-- statement:
--   The P2 M Global Theory Companion Theory Cech Delta terminal Equiv   d6eb47eef72b construction uses the P2 M Global Theory Companion Theory Cech Delta terminal Equiv   d6eb47eef72b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SheafPullConnectingCompat.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SheafPullConnectingCompat.lean#L8-L12

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_48.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafPullConnectingCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechDelta

theorem P2M_GlobalTheory_CompanionTheory_CechDelta_terminalEquiv___d6eb47eef72b {X : TopCat.{0}} {S : ShortComplex (AbSheaf X)} (hS : S.ShortExact) (n : ℕ)
    (y : Sheaf.H'.{0} S.X₃ n (⊤ : Opens X)) :
    GlobalTheory.SiteCoh.terminalEquiv S.X₁ (n + 1) isTerminalTop (GlobalTheory.SheafLES.δ hS n ⊤ y) =
      H.δ hS n (n + 1) rfl (GlobalTheory.SiteCoh.terminalEquiv S.X₃ n isTerminalTop y) := by sorry

alias «GlobalTheory».«CompanionTheory».«CechDelta».«terminalEquiv_δ» := P2M_GlobalTheory_CompanionTheory_CechDelta_terminalEquiv___d6eb47eef72b
