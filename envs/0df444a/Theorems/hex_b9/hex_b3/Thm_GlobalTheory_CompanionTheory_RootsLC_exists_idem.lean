-- Prove2me | Theorems.hex_b9.hex_b3.Thm_GlobalTheory_CompanionTheory_RootsLC_exists_idem
-- name    : GlobalTheory.CompanionTheory.RootsLC.exists_idem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:05:49.667852+00:00
-- url     : https://prove2.me/theorems/b9b3fa46-028f-5afd-bffb-d6cb61c00b68
-- title:
--   Roots LC: exists idem
-- statement:
--   The Roots LC construction uses the exists idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentsOfPrimePowerRootOfUnity.lean#L120-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentsOfPrimePowerRootOfUnity.lean#L120-L143

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLocalizationAwayInRing
import Definitions.hex_ac.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisor
import Definitions.hex_a4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIdempotentLiftTiltStatement
import Definitions.hex_9c.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsOfPrimePowerRootOfUnity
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RootsLC

theorem GlobalTheory.CompanionTheory.RootsLC.exists_idem {S : Type} [CommRing S] (ϖ : S) (h0 : ϖ ∈ nonZeroDivisors S) (hV : R.Val ϖ)
    (n : ℕ) (t : S) (ht : t * t = ϖ ^ n * t) : ∃ y, ϖ ^ n * y = t ∧ y * y = y := by sorry
