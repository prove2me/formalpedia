-- Prove2me | Theorems.hex_52.hex_c0.Thm_GlobalTheory_ArchNorm_sizes
-- name    : GlobalTheory.ArchNorm.sizes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:11:17.964266+00:00
-- url     : https://prove2.me/theorems/52c01e3e-5afc-5b51-a5e6-9f3985260120
-- title:
--   Arch Norm: sizes
-- statement:
--   The Arch Norm construction uses the sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LatticeUnitNormSqNonneg.lean#L104-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LatticeUnitNormSqNonneg.lean#L104-L203

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLe
import Definitions.hex_90.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanInfPosLogLe
import Definitions.hex_d0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCoeffMonomial
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariant
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_18.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPairCoordinatesConjugateBoundStatement
import Definitions.hex_de.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoundMeansPosLogAreaNormalisedThetaStatement
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicDataStatement
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizesStatement
import Definitions.hex_b2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeUnitNormSqNonneg
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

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
open GlobalTheory GlobalTheory.ArchNorm
set_option maxHeartbeats 1600000

theorem GlobalTheory.ArchNorm.sizes (f N a d s Q ch cT ca cd : ℕ) (B L r ν A : ℝ) (hf : 1 ≤ f) (hN : 1 ≤ N) (had : a ≤ d)
    (hd : d ≤ 2 * N) (hs : (s : ℝ) ≤ 2 * f * B) (hQ : 0 < Q) (hB : 1 ≤ B) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hrL : Real.log r ≤ L) (hν : 0 ≤ ν) (hA : 0 ≤ A) (hch : ch ≤ cd * Q ^ (d ^ 2 + 4))
    (hcT : cT ≤ 2 ^ (d * s))
    (hcd : (cd : ℝ) ≤ (12 * (f : ℝ) ^ 2 * (d : ℝ) ^ 4 * r ^ 2) ^ (6 * f * d ^ 2))
    (hca : (ca : ℝ) ≤ (12 * (f : ℝ) ^ 2 * (a : ℝ) ^ 4 * r ^ 2) ^ (6 * f * a ^ 2)) :
    (ch : ℝ) * cT * ((ca : ℝ) ^ 2 * (Q : ℝ) ^ (a * d) * (((a.factorial : ℝ) ^ s) ^ 2 *
      (3 * (2 * ((f * a * d : ℕ) : ℝ) * r + 1) ^ (f * a * d) * ν ^ (f * a * d) *
        (2 * Real.exp 1 * Real.pi * B / A) ^ (a * s)))) ≤
    Real.exp (1100 * f * (2 * (N : ℝ)) * B * (L + Real.log (B * (2 * (N : ℝ)))) +
      1100 * f * (N : ℝ) ^ 2 * (L + Real.log ((f : ℝ) * (2 * (N : ℝ)) * B)) + 1100 * (N : ℝ) ^ 2 * Real.log Q +
      (4 * f * (N : ℝ) ^ 2 * Real.posLog ν + 4 * f * N * B * Real.posLog A⁻¹)) := by sorry
