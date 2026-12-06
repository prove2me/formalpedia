-- Prove2me | Theorems.hex_cf.hex_0a.Thm_GlobalTheory_T_cuspidalOperators_vanishingRadicalIntegrals_unitaryGroup
-- name    : GlobalTheory.T.cuspidalOperators_vanishingRadicalIntegrals_unitaryGroup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:44:22.517733+00:00
-- url     : https://prove2.me/theorems/cf0a9951-2d28-5fec-9657-0c4f99f4f7f7
-- title:
--   T: cuspidal Operators vanishing Radical Integrals unitary Group
-- statement:
--   The T construction uses the cuspidal Operators vanishing Radical Integrals unitary Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CuspidalOperatorsVanishingRadicalIntegralsUnitarStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CuspidalOperatorsVanishingRadicalIntegralsUnitarStatement.lean#L11-L12

import Mathlib
import Definitions.hex_b3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspidalOperatorsVanishingRadicalIntegralsUnitary
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_ae.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspidalOperatorsVanishingRadicalIntegralsUnitarStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Cusp GlobalTheory.IndefiniteRowSideFullHecke.CuspidalNoRadicalFixed
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cuspidalOperators_vanishingRadicalIntegrals_unitaryGroup : GlobalTheory.Published.CuspTraceClass → ∀ (D : D7) (V : HSp D) (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant], CuspidalOperators V μ := by sorry
