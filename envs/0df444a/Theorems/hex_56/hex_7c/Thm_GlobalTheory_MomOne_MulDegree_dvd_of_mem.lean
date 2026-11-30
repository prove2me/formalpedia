-- Prove2me | Theorems.hex_56.hex_7c.Thm_GlobalTheory_MomOne_MulDegree_dvd_of_mem
-- name    : GlobalTheory.MomOne.MulDegree.dvd_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:53:03.411799+00:00
-- url     : https://prove2.me/theorems/567cf631-0b2e-5ca7-a7e8-a9ee9a83b5d0
-- title:
--   Mul Degree: dvd of mem
-- statement:
--   The Mul Degree construction uses the dvd of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsUnitCoeffMulSeriesLeNorm.lean#L61-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsUnitCoeffMulSeriesLeNorm.lean#L61-L72

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_1f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsNumeratorOfInvolution
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_ed.hex_88.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormLeOfDistinct
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_6e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralWeierstrassChartXyUnitSeries
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_fb.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUnitCoeffMulSeriesLeNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.MulDegree
open Module

theorem GlobalTheory.MomOne.MulDegree.dvd_of_mem (L : PeriodPair) (K : ℕ) (hK : 0 < K) (m a b : ℤ)
    (h : (m : ℂ) / K * (a * L.ω₁ + b * L.ω₂) ∈ L.lattice) : (K : ℤ) ∣ m * a ∧ (K : ℤ) ∣ m * b := by sorry
