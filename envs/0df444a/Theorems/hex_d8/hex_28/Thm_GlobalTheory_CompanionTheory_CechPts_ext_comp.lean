-- Prove2me | Theorems.hex_d8.hex_28.Thm_GlobalTheory_CompanionTheory_CechPts_ext_comp
-- name    : GlobalTheory.CompanionTheory.CechPts.ext_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:27:26.088162+00:00
-- url     : https://prove2.me/theorems/d828ea7c-458b-5296-8211-ef186f3a8401
-- title:
--   Cech Pts: ext comp
-- statement:
--   The Cech Pts construction uses the ext comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompOfCechPt.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompOfCechPt.lean#L26-L40

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_6a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompOfCechPt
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechPts
open CategoryTheory.Limits
variable {Y X : Scheme.{0}} (f : Y ⟶ X)

theorem GlobalTheory.CompanionTheory.CechPts.ext_comp {k : ℕ} {U : Scheme.{0}} (z z' : Sx (cech f) k U)
    (hb : baseOf f z = baseOf f z') (hc : ∀ i, compOf f z i = compOf f z' i) : z = z' := by sorry
