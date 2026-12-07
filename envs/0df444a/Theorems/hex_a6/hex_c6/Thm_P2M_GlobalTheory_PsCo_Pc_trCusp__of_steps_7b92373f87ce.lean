-- Prove2me | Theorems.hex_a6.hex_c6.Thm_P2M_GlobalTheory_PsCo_Pc_trCusp__of_steps_7b92373f87ce
-- name    : P2M_GlobalTheory_PsCo_Pc_trCusp__of_steps_7b92373f87ce
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:49:58.295222+00:00
-- url     : https://prove2.me/theorems/a6c60481-ea28-57c5-b442-78c421daa483
-- title:
--   P2 M Global Theory Ps Co Pc tr Cusp  of steps 7b92373f87ce: P2 M Global Theory Ps Co Pc tr Cusp  of steps 7b92373f87ce
-- statement:
--   The P2 M Global Theory Ps Co Pc tr Cusp  of steps 7b92373f87ce construction uses the P2 M Global Theory Ps Co Pc tr Cusp  of steps 7b92373f87ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceEqXOfGeomExpansionX.lean#L366-L480
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceEqXOfGeomExpansionX.lean#L366-L480

import Mathlib
import Definitions.hex_43.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TestFnConstTermVanishX
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Definitions.hex_a8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealStableOfCharacters
import Definitions.hex_1e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricExpansionOfParts
import Definitions.hex_e1.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceEqualityOfGeomExpansion
import Definitions.hex_a6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceInputsImplyCuspidalTrace
import Definitions.hex_59.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalTraceMultiplicityGiven
import Definitions.hex_69.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesOddRankGap
import Definitions.hex_c7.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalSpectrumFinitenessOfDecayHarishChandraStatement
import Definitions.hex_c8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceEqXOfGeomExpansionX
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
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult GlobalTheory.TrMultEnd
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_PsCo_Pc_trCusp__of_steps_7b92373f87ce (hL : LocalPC) (hF : SpecFin) (hT : GlobalTheory.TrMult.SpecTraceX) (hS : Separation)
    (hE : TraceEqX) : TRCusp' := by sorry

alias «GlobalTheory».«PsCo».«Pc».«trCusp'_of_steps» := P2M_GlobalTheory_PsCo_Pc_trCusp__of_steps_7b92373f87ce
