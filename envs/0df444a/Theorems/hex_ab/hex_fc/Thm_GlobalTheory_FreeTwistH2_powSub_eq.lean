-- Prove2me | Theorems.hex_ab.hex_fc.Thm_GlobalTheory_FreeTwistH2_powSub_eq
-- name    : GlobalTheory.FreeTwistH2.powSub_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:36:48.360411+00:00
-- url     : https://prove2.me/theorems/abfc6ef6-868c-5b96-a8de-0e6a4d2a42d6
-- title:
--   Free Twist H2: pow Sub eq
-- statement:
--   The Free Twist H2 construction uses the pow Sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGeneratorH2Twist.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGeneratorH2Twist.lean#L21-L27

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_e6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousTwoCocycleMultipleOfFundamental
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisible
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_7e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCocyclesQuotientPowSmulModuleStatement
import Definitions.hex_33.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteOfPadicCoeffStatement
import Definitions.hex_89.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntRingHomContinuousOfPadicCoeffStatement
import Definitions.hex_0a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CycEqImageStatement
import Definitions.hex_6c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoCocycleMemCoboundariesOfModUniformizerPowStatement
import Definitions.hex_18.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoCocycleFundamentalMultipleModPowStatement
import Definitions.hex_18.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalTwoCocycleMultipleNotCoboundaryStatement
import Definitions.hex_51.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGeneratorH2Twist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2 GlobalTheory.LocDualInt
noncomputable section
open GlobalTheory GlobalTheory.FreeTwistH2

theorem GlobalTheory.FreeTwistH2.powSub_eq {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
    (hϖ : Irreducible ϖ) (n : ℕ) :
    ((powSub (M := O) ϖ n : Submodule O O) : Set O) = ((IsLocalRing.maximalIdeal O ^ n : Ideal O) : Set O) := by sorry
