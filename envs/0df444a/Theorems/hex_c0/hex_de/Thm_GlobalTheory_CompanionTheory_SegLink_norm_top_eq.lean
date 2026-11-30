-- Prove2me | Theorems.hex_c0.hex_de.Thm_GlobalTheory_CompanionTheory_SegLink_norm_top_eq
-- name    : GlobalTheory.CompanionTheory.SegLink.norm_top_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:15:08.490663+00:00
-- url     : https://prove2.me/theorems/c0de22ab-6021-5b48-8949-3a5c1a13a22a
-- title:
--   Seg Link: norm top eq
-- statement:
--   The Seg Link construction uses the norm top eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentredSegmentSquareIntegrable.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentredSegmentSquareIntegrable.lean#L27-L30

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_da.hex_75.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_TemperedProducts_CentredSegSqInt
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_14.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleIrreducibleCentralScalarStatement
import Definitions.hex_1b.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealPowPartialSegmentLtOneStatement
import Definitions.hex_3f.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetTwoFactorCentralCharacterMulStatement
import Definitions.hex_ac.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentJacquetTwoFactorSplitStatement
import Definitions.hex_c4.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepCentralCharacterFormulaStatement
import Definitions.hex_66.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingUnitAbsPowBoundsStatement
import Definitions.hex_3c.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterTwistPowDegreeStatement
import Definitions.hex_64.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterEqOfScalarStatement
import Definitions.hex_eb.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentredSegmentSquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegLink

theorem GlobalTheory.CompanionTheory.SegLink.norm_top_eq (r A : ℝ) (d d0 l0 l1 m : ℕ) (h : d0 = d) :
    (r * (A ^ l1) ^ d) ^ l0 * (A ^ d0) ^ m = r ^ l0 * A ^ (d * (l0 * l1 + m)) := by sorry
