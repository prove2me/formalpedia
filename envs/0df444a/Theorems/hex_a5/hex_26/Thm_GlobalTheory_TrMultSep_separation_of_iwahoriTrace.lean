-- Prove2me | Theorems.hex_a5.hex_26.Thm_GlobalTheory_TrMultSep_separation_of_iwahoriTrace
-- name    : GlobalTheory.TrMultSep.separation_of_iwahoriTrace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:26:37.166398+00:00
-- url     : https://prove2.me/theorems/a526d8a9-6ccb-549c-8a5d-e6300035cc09
-- title:
--   Tr Mult Sep: separation of iwahori Trace
-- statement:
--   The Tr Mult Sep construction uses the separation of iwahori Trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceSeparationOfIwahoriTrace.lean#L24-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceSeparationOfIwahoriTrace.lean#L24-L67

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_5a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleRepHasTraceFiniteAdelicPureTensorFunctStatement
import Definitions.hex_31.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleIrreducibleTorusCharactersStatement
import Definitions.hex_07.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoeffEqZeroOfSumTraceProjectionsInequivalentIrreStatement
import Definitions.hex_39.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTestFamiliesProjectedTranslationOperatorsStatement
import Definitions.hex_47.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIrreducibleAdmissibleLocalComponentFiniteAStatement
import Definitions.hex_ed.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureTensorTraceEqConstMulLocalTraceStatement
import Definitions.hex_4c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceSeparationOfIwahoriTrace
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
noncomputable section
open GlobalTheory GlobalTheory.TrMultSep

theorem GlobalTheory.TrMultSep.separation_of_iwahoriTrace (hI : GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets.IwahoriTrace) (hE : GlobalTheory.IndefiniteRowSideFullHecke.ExponentSeparationTwistedDiscreteSeries.ExponentsSeparate) :
    Separation := by sorry
