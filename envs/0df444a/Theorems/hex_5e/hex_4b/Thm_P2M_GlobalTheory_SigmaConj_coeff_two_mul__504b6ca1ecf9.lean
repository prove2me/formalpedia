-- Prove2me | Theorems.hex_5e.hex_4b.Thm_P2M_GlobalTheory_SigmaConj_coeff_two_mul__504b6ca1ecf9
-- name    : P2M_GlobalTheory_SigmaConj_coeff_two_mul__504b6ca1ecf9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:13:53.269191+00:00
-- url     : https://prove2.me/theorems/5e4b3df4-1b17-5269-9b67-f2d7893d8930
-- title:
--   P2 M Global Theory Sigma Conj coeff two mul  504b6ca1ecf9: P2 M Global Theory Sigma Conj coeff two mul  504b6ca1ecf9
-- statement:
--   The P2 M Global Theory Sigma Conj coeff two mul  504b6ca1ecf9 construction uses the P2 M Global Theory Sigma Conj coeff two mul  504b6ca1ecf9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisTaylorSeriesCanonicalOddThetaAll.lean#L165-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisTaylorSeriesCanonicalOddThetaAll.lean#L165-L167

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_11.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsMulEqPolynomialWeierstrassP
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_81.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Topology
open Filter
noncomputable section
open GlobalTheory GlobalTheory.SigmaConj
open PowerSeries
variable {R S : Type} [CommRing R] [CommRing S]

theorem P2M_GlobalTheory_SigmaConj_coeff_two_mul__504b6ca1ecf9 (f g : R⟦X⟧) : coeff 2 (f * g) =
    coeff 0 f * coeff 2 g + coeff 1 f * coeff 1 g + coeff 2 f * coeff 0 g := by sorry

alias «GlobalTheory».«SigmaConj».«coeff_two_mul'» := P2M_GlobalTheory_SigmaConj_coeff_two_mul__504b6ca1ecf9
