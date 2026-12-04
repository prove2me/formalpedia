-- Prove2me | Theorems.hex_84.hex_5f.Thm_GlobalTheory_TrIdem_isIntegralOp_smoothOp
-- name    : GlobalTheory.TrIdem.isIntegralOp_smoothOp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:34:46.89226+00:00
-- url     : https://prove2.me/theorems/845f1625-d3bb-5c07-8e3b-966c6aaee030
-- title:
--   Tr Idem: is Integral Op smooth Op
-- statement:
--   The Tr Idem construction uses the is Integral Op smooth Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTypeIwahoriMaximalCompactIdempotentFamily.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTypeIwahoriMaximalCompactIdempotentFamily.lean#L28-L37

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_60.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralMulRightOfCompact
import Definitions.hex_db.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelFamOfNotMem
import Definitions.hex_95.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureTensorOperatorEqOffPlaceMulAtPlaceStatement
import Definitions.hex_ee.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FixedOfForallLocalSubgroupFixedFiniteAdelicStatement
import Definitions.hex_0c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegratedOperatorNormalizedIndicatorProdFixedStatement
import Definitions.hex_23.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeIdempotentOperatorFixSpanImagesStatement
import Definitions.hex_b5.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRestrictedFiniteTensorFamilyTypeIdempotentsStatement
import Definitions.hex_46.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GroupConvolutionNormalizedIndicatorSelfStatement
import Definitions.hex_1a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothRepIntegratedOperatorNormalizedIndicatorFiStatement
import Definitions.hex_05.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTypeLevelFamilyIsOpenLeLatticeStabilizerStatement
import Definitions.hex_3c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTypeIwahoriMaximalCompactIdempotentFamily
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.TrIdem
noncomputable section
open GlobalTheory GlobalTheory.TrIdem

theorem GlobalTheory.TrIdem.isIntegralOp_smoothOp {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G W} (hρ : GlobalTheory.PRep.IsSmooth ρ) {f : G → ℂ} (hf : IsLocallyConstant f ∧ HasCompactSupport f) :
    GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets.IsIntegralOp μ ρ f (smoothOp ρ μ f) := by sorry
