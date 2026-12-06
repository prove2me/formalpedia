-- Prove2me | Theorems.hex_c8.hex_fb.Thm_GlobalTheory_TraceEqTwo_traceEq_of_geomExpansion
-- name    : GlobalTheory.TraceEqTwo.traceEq_of_geomExpansion
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:09:06.692842+00:00
-- url     : https://prove2.me/theorems/c8fb4b12-1328-5abb-85a3-3b5fd47af608
-- title:
--   Trace Eq Two: trace Eq of geom Expansion
-- statement:
--   The Trace Eq Two construction uses the trace Eq of geom Expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceEqualityOfGeomExpansion.lean#L17-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceEqualityOfGeomExpansion.lean#L17-L49

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_a6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestFunctionsTransportLocalLatticeIsometriesStatement
import Definitions.hex_3b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableOrbitalIntegralPreservedLatticeIsometryStatement
import Definitions.hex_e1.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceEqualityOfGeomExpansion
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
noncomputable section
open GlobalTheory GlobalTheory.TraceEqTwo

theorem GlobalTheory.TraceEqTwo.traceEq_of_geomExpansion : GeomExpansion → TraceEq := by sorry
