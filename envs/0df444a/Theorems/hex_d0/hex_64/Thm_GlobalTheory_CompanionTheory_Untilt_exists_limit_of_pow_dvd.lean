-- Prove2me | Theorems.hex_d0.hex_64.Thm_GlobalTheory_CompanionTheory_Untilt_exists_limit_of_pow_dvd
-- name    : GlobalTheory.CompanionTheory.Untilt.exists_limit_of_pow_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:41:27.631748+00:00
-- url     : https://prove2.me/theorems/d0640b46-0edc-56d8-949c-6886f53861aa
-- title:
--   Untilt: exists limit of pow dvd
-- statement:
--   The Untilt construction uses the exists limit of pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompatibleRootsLiftToTilt.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompatibleRootsLiftToTilt.lean#L26-L28

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_ec.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SharpSurjectiveKerSpan
import Definitions.hex_5a.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UntiltAdicCompleteStatement
import Definitions.hex_9e.hex_c5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemPow
import Definitions.hex_8e.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleRootsLiftToTilt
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Untilt
variable {R : Type*} [CommRing R]

theorem GlobalTheory.CompanionTheory.Untilt.exists_limit_of_pow_dvd {π : R} (h : IsPrecomplete (Ideal.span {π}) R) (f : ℕ → R)
    (hf : ∀ n : ℕ, π ^ n ∣ f (n + 1) - f n) : ∃ L, ∀ n : ℕ, π ^ n ∣ f n - L := by sorry
