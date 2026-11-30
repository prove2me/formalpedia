-- Prove2me | Theorems.hex_67.hex_1c.Thm_GlobalTheory_CompanionTheory_FrobFixed_fix_one
-- name    : GlobalTheory.CompanionTheory.FrobFixed.fix_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:51:13.663659+00:00
-- url     : https://prove2.me/theorems/671c2405-d34b-408b-abd3-a73a97cf2e93
-- title:
--   Frob Fixed: fix one
-- statement:
--   The Frob Fixed construction uses the fix one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrthogonalIdempotentsOfPowPrimeEqSelf.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrthogonalIdempotentsOfPowPrimeEqSelf.lean#L81-L84

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_dc.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalIdempotentsOfPowPrimeEqSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrobFixed

theorem GlobalTheory.CompanionTheory.FrobFixed.fix_one : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (x : A.A), x ^ l = x → ∃ e : ZMod l → A.A, (haveI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩; CompleteOrthogonalIdempotents e ∧ ∀ c, e c * (x - (c.val : A.A)) = 0) := by sorry
