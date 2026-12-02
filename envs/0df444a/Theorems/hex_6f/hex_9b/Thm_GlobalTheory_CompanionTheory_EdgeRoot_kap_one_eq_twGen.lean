-- Prove2me | Theorems.hex_6f.hex_9b.Thm_GlobalTheory_CompanionTheory_EdgeRoot_kap_one_eq_twGen
-- name    : GlobalTheory.CompanionTheory.EdgeRoot.kap_one_eq_twGen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:27:21.447028+00:00
-- url     : https://prove2.me/theorems/6f9b7de7-1068-5a49-8520-cf340305f66e
-- title:
--   Edge Root: kap one eq tw Gen
-- statement:
--   The Edge Root construction uses the kap one eq tw Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KapOneEqTwGen.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KapOneEqTwGen.lean#L8-L29

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_f5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KapOneEqTwGen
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EdgeRoot

theorem GlobalTheory.CompanionTheory.EdgeRoot.kap_one_eq_twGen (hRep : CrystallineSemistableComparison.E.RepRoot) (hKap : CrystallineSemistableComparison.E.KapSpec) {q : ℕ} (i : ℤ) {U : Scheme.{0}}
    (ζ : Prim q Γ(U, ⊤)) : kap i ζ 1 = twGen i ζ := by sorry
