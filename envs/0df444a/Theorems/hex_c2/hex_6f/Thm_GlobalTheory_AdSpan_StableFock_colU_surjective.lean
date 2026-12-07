-- Prove2me | Theorems.hex_c2.hex_6f.Thm_GlobalTheory_AdSpan_StableFock_colU_surjective
-- name    : GlobalTheory.AdSpan.StableFock.colU_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:48:07.17998+00:00
-- url     : https://prove2.me/theorems/c26f2a23-55c4-525b-8ca0-0d5b6e47f1a8
-- title:
--   Stable Fock: col U surjective
-- statement:
--   The Stable Fock construction uses the col U surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StableFockSpanContainsRowHighestPolynomials.lean#L81-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StableFockSpanContainsRowHighestPolynomials.lean#L81-L101

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_07.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorTestThetaZeroEqThetaSeries
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_c5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormRationality
import Definitions.hex_a2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealSmulSplit
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealPointStandardSourceUnitaryComponentsStatement
import Definitions.hex_36.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionRealPointFockVectorsScalarColumnActionStatement
import Definitions.hex_54.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialVectorInjectiveNonzeroVacuumStatement
import Definitions.hex_93.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReversedMinorProductMemHarmonicRowHighestStatement
import Definitions.hex_38.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStableStatement
import Definitions.hex_85.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StableFockSpanContainsRowHighestPolynomials
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdSpan GlobalTheory.AdSpan.StableFock

theorem GlobalTheory.AdSpan.StableFock.colU_surjective : ∀ (D : D7) (S T : HSp D) (C : Ctx S T) (u : C.X.Ψ → GL (Fin S.rank) ℂ), (∀ σ, (u σ : Matrix (Fin S.rank) (Fin S.rank) ℂ) ∈ Matrix.unitaryGroup (Fin S.rank) ℂ) → ∃ h ∈ GinfC S, GlobalTheory.Ker.ColChange.colU C h = u := by sorry
