-- Prove2me | Theorems.hex_8d.hex_25.Thm_P2M_GlobalTheory_CobModP_constantCoeff_subst_of_zero__88dfa4e8138c
-- name    : P2M_GlobalTheory_CobModP_constantCoeff_subst_of_zero__88dfa4e8138c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T03:10:20.272477+00:00
-- url     : https://prove2.me/theorems/8d25d761-4dc6-55a4-9ab8-742c5a446430
-- title:
--   P2 M Global Theory Cob Mod P constant Coeff subst of zero  88dfa4e8138c: P2 M Global Theory Cob Mod P constant Coeff subst of zero  88dfa4e8138c
-- statement:
--   The P2 M Global Theory Cob Mod P constant Coeff subst of zero  88dfa4e8138c construction uses the P2 M Global Theory Cob Mod P constant Coeff subst of zero  88dfa4e8138c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupCocycleCoboundaryModPrime.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupCocycleCoboundaryModPrime.lean#L14-L20

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_03.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesLiftQuotient
import Definitions.hex_6d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfPullbackNmulCoboundaryStatement
import Definitions.hex_6c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapCoboundarySwapPullbackCommuteStatement
import Definitions.hex_79.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCommFormalGroupLawMapNatMultipleStatement
import Definitions.hex_59.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalChartQuotientByIdealWithPrimePowStatement
import Definitions.hex_14.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupCocycleCoboundaryModPrime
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

theorem P2M_GlobalTheory_CobModP_constantCoeff_subst_of_zero__88dfa4e8138c {σ τ R : Type} [CommRing R] [Finite σ]
    {a : σ → MvPowerSeries τ R} (ha0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by sorry

alias «GlobalTheory».«CobModP».«constantCoeff_subst_of_zero'» := P2M_GlobalTheory_CobModP_constantCoeff_subst_of_zero__88dfa4e8138c
