-- Prove2me | Theorems.hex_c9.hex_14.Thm_CrystallineSemistableComparison_Pb_fac_ex
-- name    : CrystallineSemistableComparison.Pb.fac_ex
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:27:34.897825+00:00
-- url     : https://prove2.me/theorems/c9143a8b-68a8-5a12-8f3f-7c2c0dd531da
-- title:
--   Pb: fac ex
-- statement:
--   The Pb construction uses the fac ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusFactorisation/PhiAIter.lean#L87-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusFactorisation/PhiAIter.lean#L87-L118

import Mathlib
import Definitions.hex_b0.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_ExistsAlpha
import Definitions.hex_ac.hex_ce.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_NuPull
import Definitions.hex_c6.hex_6a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_BcTens
import Definitions.hex_05.hex_95.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_SmoothModelFiniteLengthLink
import Definitions.hex_c2.hex_b4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_LsSeqEq
import Definitions.hex_20.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthOfLseqFirstStatement
import Definitions.hex_e6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitDivisibleOfVanishingLevelStatement
import Definitions.hex_ae.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleFiniteLimitOfLseqStatement
import Definitions.hex_4a.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedCokernelLimitToLevelStatement
import Definitions.hex_f7.hex_c9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PhiAIter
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
open CategoryTheory AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : Res l K)
variable {N : ℕ} (hT : Mid.TeichmullerCongruence r N)

theorem CrystallineSemistableComparison.Pb.fac_ex (hmn : MuNu r hT) (hφ : ∀ w, ACris.phi ℂ_[l] l (r.w w) = r.w (WittVector.frobenius w))
    (hσ : ∀ (g : K.fixingSubgroup) w, ACris.galCris (IntermediateField.fixingSubgroupEquiv K g) (r.w w) = r.w w) :
    ∃ F : Fac r N, Pinned r hT F := by sorry
