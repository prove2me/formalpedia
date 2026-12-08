-- Prove2me | Theorems.hex_c6.hex_22.Thm_GlobalTheory_AdjTr_jHom_map_conj
-- name    : GlobalTheory.AdjTr.jHom_map_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:25:56.418509+00:00
-- url     : https://prove2.me/theorems/c622187d-3be0-5650-9d9b-f5051b6bd2ea
-- title:
--   Adj Tr: j Hom map conj
-- statement:
--   The Adj Tr construction uses the j Hom map conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealIntertwinerDownArrowTransportAdjoint.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealIntertwinerDownArrowTransportAdjoint.lean#L65-L70

import Mathlib
import Definitions.hex_24.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjRepApply
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsWeilDatumComplexConjugateOfNegHermitianSpaceStatement
import Definitions.hex_70.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjFockPureTensorMapNegFormSpaceEqStatement
import Definitions.hex_25.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsNonzeroFockVacuumConjUnitVacuumNegSpaceStatement
import Definitions.hex_82.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealIntertwinerDownArrowTransportAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Chain.RealIt GlobalTheory.PairLift
noncomputable section
open GlobalTheory GlobalTheory.AdjTr
variable {D : D7}
open GlobalTheory.FockAdjoint

theorem GlobalTheory.AdjTr.jHom_map_conj {S T : HSp D} (A : Fr S) (B : Fr T) (P : PolF D T.rank S.rank) :
    jHom A B (MvPolynomial.map (starRingEnd ℂ) P) = swapHom A B P := by sorry
