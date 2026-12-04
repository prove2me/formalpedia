-- Prove2me | Theorems.hex_7d.hex_24.Thm_GlobalTheory_CompanionTheory_TensOne_hK
-- name    : GlobalTheory.CompanionTheory.TensOne.hK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:58:01.264692+00:00
-- url     : https://prove2.me/theorems/7d247280-00b5-574a-ab22-37015a6e2de8
-- title:
--   Tens One: h K
-- statement:
--   The Tens One construction uses the h K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorLiftKernelModPrime.lean#L158-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorLiftKernelModPrime.lean#L158-L177

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_9e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingComparisonOfBaseStatement
import Definitions.hex_5f.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRingAdicCompletePrimeRegular
import Definitions.hex_48.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExpansionSurjectiveAdditiveLinearStatement
import Definitions.hex_9c.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExpansionEqZeroIffCoeffsMemStatement
import Definitions.hex_24.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorLiftKernelModPrime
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensOne
open TensorProduct
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.TensOne.hK (A : PAlg l) (s : Finset ℕ) (w : ℕ → A.W)
    (h : ∑ k ∈ s, A.cris 1 (d (l * k)) * A.toAcr 1 (w k) = 0) (k : ℕ) (hks : k ∈ s) :
    w k ∈ Ideal.span {algebraMap (Ainf l) A.W r0, (l : A.W)} := by sorry
