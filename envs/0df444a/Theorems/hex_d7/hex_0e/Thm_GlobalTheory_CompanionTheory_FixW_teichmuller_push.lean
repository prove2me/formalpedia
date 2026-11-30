-- Prove2me | Theorems.hex_d7.hex_0e.Thm_GlobalTheory_CompanionTheory_FixW_teichmuller_push
-- name    : GlobalTheory.CompanionTheory.FixW.teichmuller_push
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:53:01.638334+00:00
-- url     : https://prove2.me/theorems/d70e4305-9a29-4976-912a-266f6029aa99
-- title:
--   Fix W: teichmuller push
-- statement:
--   The Fix W construction uses the teichmuller push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemFixedIffIdempotentSum.lean#L80-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemFixedIffIdempotentSum.lean#L80-L95

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_dc.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalIdempotentsOfPowPrimeEqSelf
import Definitions.hex_88.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFixedIffIdempotentSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FixW
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
local notation "τ" => WittVector.teichmuller l

theorem GlobalTheory.CompanionTheory.FixW.teichmuller_push {I J : Type} [Fintype I] [DecidableEq J] {e : I → A.A}
    (he : CompleteOrthogonalIdempotents e) (v : I → J) (c : J) :
    τ (∑ i with v i = c, e i) = ∑ i with v i = c, τ (e i) := by sorry
