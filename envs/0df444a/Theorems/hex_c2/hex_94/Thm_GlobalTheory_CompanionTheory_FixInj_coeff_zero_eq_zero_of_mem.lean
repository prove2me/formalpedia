-- Prove2me | Theorems.hex_c2.hex_94.Thm_GlobalTheory_CompanionTheory_FixInj_coeff_zero_eq_zero_of_mem
-- name    : GlobalTheory.CompanionTheory.FixInj.coeff_zero_eq_zero_of_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:51:45.136123+00:00
-- url     : https://prove2.me/theorems/c294d04e-4c81-5bff-b202-c97509e4d84a
-- title:
--   Fix Inj: coeff zero eq zero of mem
-- statement:
--   The Fix Inj construction uses the coeff zero eq zero of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentSumInjective.lean#L11-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentSumInjective.lean#L11-L44

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2a.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentSumInjective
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FixInj
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.FixInj.coeff_zero_eq_zero_of_mem (A : PAlg l) :
    ∀ (n : ℕ) (d : ℤ) (x : A.W), ¬ ((l : ℤ) ^ n ∣ d) →
      (d : A.W) * x ∈ Ideal.span {(l : A.W) ^ n} → x.coeff 0 = 0 := by sorry
