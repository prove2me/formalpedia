-- Prove2me | Theorems.hex_54.hex_5d.Thm_GlobalTheory_CompanionTheory_CocCls_dlog_rel
-- name    : GlobalTheory.CompanionTheory.CocCls.dlog_rel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:31:01.641483+00:00
-- url     : https://prove2.me/theorems/545d2355-7ac0-57b8-bd60-0edbdca8bec2
-- title:
--   Coc Cls: dlog rel
-- statement:
--   The Coc Cls construction uses the dlog rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CrystallineCocycleClosed.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CrystallineCocycleClosed.lean#L30-L34

import Mathlib
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_3f.hex_92.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_DatPull
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_36.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerLogMultiplicativeStatement
import Definitions.hex_8a.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineCocycleClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GroundTheory.PAdicHodge
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CocCls
open CrystallineSemistableComparison.B
variable {A A' : Type} [CommRing A] [CommRing A'] {J : Ideal A} {J' : Ideal A'}

theorem GlobalTheory.CompanionTheory.CocCls.dlog_rel (δ : DividedPowers J) (N : ℕ)
    (hN : ∀ k, N ≤ k → ∀ x ∈ J, (k.factorial : A) * δ.dpow (k + 1) x = 0) {a b c e : A}
    (ha : a - 1 ∈ J) (hb : b - 1 ∈ J) (hc : c - 1 ∈ J) (he : e - 1 ∈ J) (h : a * b = c * e) :
    dlog δ N a + dlog δ N b = dlog δ N c + dlog δ N e := by sorry
