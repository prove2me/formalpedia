-- Prove2me | Theorems.hex_c9.hex_84.Thm_P2M_GlobalTheory_CompanionTheory_CechDelta_hPull___fd36d6811c0a
-- name    : P2M_GlobalTheory_CompanionTheory_CechDelta_hPull___fd36d6811c0a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:16:56.537512+00:00
-- url     : https://prove2.me/theorems/c984e0ae-5d07-5ea2-8230-d5bf27885905
-- title:
--   P2 M Global Theory Companion Theory Cech Delta h Pull   fd36d6811c0a: P2 M Global Theory Companion Theory Cech Delta h Pull   fd36d6811c0a
-- statement:
--   The P2 M Global Theory Companion Theory Cech Delta h Pull   fd36d6811c0a construction uses the P2 M Global Theory Companion Theory Cech Delta h Pull   fd36d6811c0a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SheafPullConnectingCompat.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SheafPullConnectingCompat.lean#L14-L23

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

theorem P2M_GlobalTheory_CompanionTheory_CechDelta_hPull___fd36d6811c0a {X Y : TopCat.{0}} (f : X ⟶ Y) {S : ShortComplex (AbSheaf Y)} {S' : ShortComplex (AbSheaf X)}
    (hS : S.ShortExact) (hS' : S'.ShortExact) (α : S ⟶ S'.map (push f)) (n : ℕ) (x : Sheaf.H.{0} S.X₃ n) :
    hPull f α.τ₁ (n + 1) (H.δ hS n (n + 1) rfl x) = H.δ hS' n (n + 1) rfl (hPull f α.τ₃ n x) := by sorry

alias «GlobalTheory».«CompanionTheory».«CechDelta».«hPull_δ» := P2M_GlobalTheory_CompanionTheory_CechDelta_hPull___fd36d6811c0a
