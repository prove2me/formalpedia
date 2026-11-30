-- Prove2me | Theorems.hex_9d.hex_07.Thm_GlobalTheory_CompanionTheory_FixW_exists_idemSum
-- name    : GlobalTheory.CompanionTheory.FixW.exists_idemSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:29.828003+00:00
-- url     : https://prove2.me/theorems/9d07997a-c825-5969-ae75-271002bdcfc3
-- title:
--   Fix W: exists idem Sum
-- statement:
--   The Fix W construction uses the exists idem Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemFixedIffIdempotentSum.lean#L108-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemFixedIffIdempotentSum.lean#L108-L128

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

theorem GlobalTheory.CompanionTheory.FixW.exists_idemSum (n : ℕ) {I : Type} [Fintype I] (v : I → ℕ) (e : I → A.A)
    (he : CompleteOrthogonalIdempotents e) :
    ∃ e' : ZMod (l ^ n) → A.A,
      (haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
       CompleteOrthogonalIdempotents e') ∧
      Ideal.Quotient.mk (Ideal.span {(l : A.W) ^ n}) (∑ i, (v i : A.W) * τ (e i)) =
        A.idemSum n e' := by sorry
