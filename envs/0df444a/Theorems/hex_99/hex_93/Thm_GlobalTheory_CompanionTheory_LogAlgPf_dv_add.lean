-- Prove2me | Theorems.hex_99.hex_93.Thm_GlobalTheory_CompanionTheory_LogAlgPf_dv_add
-- name    : GlobalTheory.CompanionTheory.LogAlgPf.dv_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:44:07.21754+00:00
-- url     : https://prove2.me/theorems/9993b29d-14a0-5a64-8a23-5077dd297956
-- title:
--   Log Alg Pf: dv add
-- statement:
--   The Log Alg Pf construction uses the dv add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatDegreeLgLe.lean#L23-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatDegreeLgLe.lean#L23-L43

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

theorem GlobalTheory.CompanionTheory.LogAlgPf.dv_add (k : ℕ) (x y : S) :
    dv k (x + y) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, dv p.1 x * dv p.2 y := by sorry
