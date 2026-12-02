-- Prove2me | Theorems.hex_7b.hex_fe.Thm_GlobalTheory_CompanionTheory_LcSp_isLcA_one
-- name    : GlobalTheory.CompanionTheory.LcSp.isLcA_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:44:05.531099+00:00
-- url     : https://prove2.me/theorems/7bfe8609-cac4-5cc4-9d8b-d681a0a49457
-- title:
--   Lc Sp: is Lc A one
-- statement:
--   The Lc Sp construction uses the is Lc A one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoeffIterateVerschiebung.lean#L129-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoeffIterateVerschiebung.lean#L129-L141

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_32.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoeffIterateVerschiebung
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LcSp
variable {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ)
variable {A n}
variable (hI : LcIdem) (H : RIn l) (hA : A.IsTest)
include hI H hA

theorem GlobalTheory.CompanionTheory.LcSp.isLcA_one : IsLcA A n 1 1 := by sorry
