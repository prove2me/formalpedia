-- Prove2me | Theorems.hex_8d.hex_97.Thm_GlobalTheory_CompanionTheory_EdgeProduct_cast_cup
-- name    : GlobalTheory.CompanionTheory.EdgeProduct.cast_cup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:27:22.869972+00:00
-- url     : https://prove2.me/theorems/8d97b536-4cad-5ecf-9bc5-a84f6d6eb125
-- title:
--   Edge Product: cast cup
-- statement:
--   The Edge Product construction uses the cast cup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecPairApply.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecPairApply.lean#L61-L64

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_7b.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecPairApply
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EdgeProduct
variable {q : ℕ} {C : Type 1} [Category.{0} C]

theorem GlobalTheory.CompanionTheory.EdgeProduct.cast_cup {E : Spc} {n m k i j : ℤ} (h : n + m = k) (hc : n + m = k) (x : Ht q E n i) (y : Ht q E m j) :
    Ht.cast hc rfl (GlobalTheory.EtC.cup q x y) = (twPair q i j).cup E h x y := by sorry
