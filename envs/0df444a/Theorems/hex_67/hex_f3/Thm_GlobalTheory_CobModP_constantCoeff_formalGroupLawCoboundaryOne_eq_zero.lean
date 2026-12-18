-- Prove2me | Theorems.hex_67.hex_f3.Thm_GlobalTheory_CobModP_constantCoeff_formalGroupLawCoboundaryOne_eq_zero
-- name    : GlobalTheory.CobModP.constantCoeff_formalGroupLawCoboundaryOne_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T03:10:43.453248+00:00
-- url     : https://prove2.me/theorems/67f36219-6a68-5507-b172-1daf2a7cdc5e
-- title:
--   Cob Mod P: constant Coeff formal Group Law Coboundary One eq zero
-- statement:
--   The Cob Mod P construction uses the constant Coeff formal Group Law Coboundary One eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupCocycleCoboundaryModPrime.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupCocycleCoboundaryModPrime.lean#L22-L29

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_03.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesLiftQuotient
import Definitions.hex_6d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfPullbackNmulCoboundaryStatement
import Definitions.hex_6c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapCoboundarySwapPullbackCommuteStatement
import Definitions.hex_79.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCommFormalGroupLawMapNatMultipleStatement
import Definitions.hex_59.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalChartQuotientByIdealWithPrimePowStatement
import Definitions.hex_14.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupCocycleCoboundaryModPrime
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.CobModP

theorem GlobalTheory.CobModP.constantCoeff_formalGroupLawCoboundaryOne_eq_zero {R : Type} [CommRing R] {d : ℕ}
    {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R} (h : ∀ i, constantCoeff (μ i) = 0)
    (f : MvPowerSeries (Fin d) R) : constantCoeff (cob1 μ f) = -constantCoeff f := by sorry
