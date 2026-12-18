-- Prove2me | Theorems.hex_53.hex_7f.Thm_GlobalTheory_BlowSmooth_perfectField_residueField
-- name    : GlobalTheory.BlowSmooth.perfectField_residueField
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T05:40:49.929827+00:00
-- url     : https://prove2.me/theorems/537fa44f-75fc-50f2-a9f1-c702e27f359b
-- title:
--   Blow Smooth: perfect Field residue Field
-- statement:
--   The Blow Smooth construction uses the perfect Field residue Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothOfRelativeDimensionBlowup.lean#L52-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothOfRelativeDimensionBlowup.lean#L52-L72

import Mathlib
import Definitions.hex_a2.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMinAt
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_b5.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTautologicalChartAtSiegelBlowupPointStatement
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalChartCentreIsCompletedEtaleLocalMapStatement
import Definitions.hex_20.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSeparationDataDefinedOverCentreFieldStatement
import Definitions.hex_51.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularLocalRingAndIsRelParam
import Definitions.hex_5a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfIsEtaleCompletion
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeCycAway
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_2e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothProjectiveStalkFactorial
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_3a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSurjectiveOfIsCplAt
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_cb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionBlowup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin
open scoped TensorProduct
open GlobalTheory GlobalTheory.BlowSmooth

theorem GlobalTheory.BlowSmooth.perfectField_residueField {o : Type} [CommRing o] [IsDedekindDomain o] [CharZero o] [Algebra.FiniteType ℤ o]
    (q : Ideal o) [q.IsPrime] : PerfectField q.ResidueField := by sorry
