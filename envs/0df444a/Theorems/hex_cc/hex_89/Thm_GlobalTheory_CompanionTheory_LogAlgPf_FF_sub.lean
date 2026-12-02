-- Prove2me | Theorems.hex_cc.hex_89.Thm_GlobalTheory_CompanionTheory_LogAlgPf_FF_sub
-- name    : GlobalTheory.CompanionTheory.LogAlgPf.FF_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:44:01.426415+00:00
-- url     : https://prove2.me/theorems/cc89898c-e85e-59c3-ba59-38310cd6c117
-- title:
--   Log Alg Pf: FF sub
-- statement:
--   The Log Alg Pf construction uses the FF sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatDegreeLgLe.lean#L102-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatDegreeLgLe.lean#L102-L109

import Mathlib
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_e6.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatDegreeLgLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LogAlgPf
open Polynomial
variable {S : Type*} [CommRing S] [Algebra ℚ S]

theorem GlobalTheory.CompanionTheory.LogAlgPf.FF_sub {T : Subring S} {x y : S} (hx : DP T x) (hy : DP T y) {N M : ℕ} (hNM : N ≤ M) :
    ∃ c ∈ T, FF M x y - FF N x y = (N.factorial : S) * c := by sorry
