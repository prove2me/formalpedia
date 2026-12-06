-- Prove2me | Theorems.hex_84.hex_51.Thm_GlobalTheory_ArchFree_norm_norm_meanInf_posLog_le
-- name    : GlobalTheory.ArchFree.norm.norm_meanInf_posLog_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:27:45.21395+00:00
-- url     : https://prove2.me/theorems/8451810d-4f45-5420-acc7-e3b2a5968d18
-- title:
--   norm: norm mean Inf pos Log le
-- statement:
--   The norm construction uses the norm mean Inf pos Log le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormMeanInfPosLogLeDefiniteThetaPair.lean#L25-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormMeanInfPosLogLeDefiniteThetaPair.lean#L25-L142

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLe
import Definitions.hex_90.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanInfPosLogLe
import Definitions.hex_d0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCoeffMonomial
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariant
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_b2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeUnitNormSqNonneg
import Definitions.hex_33.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairCoordinateConjugatesBoundedStatement
import Definitions.hex_66.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateLatticeMeansPosLogAreaThetaBoundedStatement
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_11.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugatesStatement
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicDataStatement
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizesStatement
import Definitions.hex_14.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormMeanInfPosLogLeDefiniteThetaPair
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_25.hex_57.Thm_GlobalTheory_ArchNorm_norm_meanInf_posLog_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ArchFree GlobalTheory.ArchFree.norm
open GlobalTheory.ArchNorm
set_option maxHeartbeats 800000

theorem GlobalTheory.ArchFree.norm.norm_meanInf_posLog_le : ∃ C : ℝ, 0 < C ∧ ∀ (D : D7), ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (t0 : ℂ) (Q : ℕ), Crv D cc δ → GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0 → 0 < Q → ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (σ : K →+* ℂ) (N : ℕ) (B L : ℝ) (P : Pair D cc δ t0 Q) (x : K), 1 ≤ N → 1 ≤ B → 1 ≤ L → Real.log D.host.rdE ≤ L → |logDerivativeAtOne D| ≤ L → P.Small N B → σ x = (P.norm : ℂ) → Formalism.PairingDivisionLocalBalance.meanInf K (fun v => Real.posLog ‖v.embedding x‖) ≤ C * fF D * (2 * (N : ℝ)) * B * (L + Real.log (B * (2 * (N : ℝ)))) + C * fF D * (N : ℝ) ^ 2 * (L + Real.log ((fF D : ℝ) * (2 * (N : ℝ)) * B)) + C * (N : ℝ) ^ 2 * Real.log Q := by sorry
