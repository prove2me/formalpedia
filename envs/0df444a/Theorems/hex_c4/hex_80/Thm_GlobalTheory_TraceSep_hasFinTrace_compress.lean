-- Prove2me | Theorems.hex_c4.hex_80.Thm_GlobalTheory_TraceSep_hasFinTrace_compress
-- name    : GlobalTheory.TraceSep.hasFinTrace_compress
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:09:56.624897+00:00
-- url     : https://prove2.me/theorems/c480e3a9-349b-59e5-a1d9-8f43854f9d0e
-- title:
--   Trace Sep: has Fin Trace compress
-- statement:
--   The Trace Sep construction uses the has Fin Trace compress property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoeffEqZeroOfSumTraceProjectionsInequivalentIrre.lean#L31-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoeffEqZeroOfSumTraceProjectionsInequivalentIrre.lean#L31-L49

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_90.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EndoApplyEq
import Definitions.hex_a2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoeffEqZeroOfSumTraceProjectionsInequivalentIrre
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open GlobalTheory GlobalTheory.TraceSep

theorem GlobalTheory.TraceSep.hasFinTrace_compress {V : Type} [AddCommGroup V] [Module ℂ V] (P : V →ₗ[ℂ] V) (hP : P ∘ₗ P = P)
    [FiniteDimensional ℂ (LinearMap.range P)] (A : V →ₗ[ℂ] V) :
    GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets.HasFinTrace (P ∘ₗ A ∘ₗ P)
      (LinearMap.trace ℂ (LinearMap.range P) (P.rangeRestrict ∘ₗ A ∘ₗ (LinearMap.range P).subtype)) := by sorry
