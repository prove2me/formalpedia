-- Prove2me | Theorems.hex_7d.hex_de.Thm_GlobalTheory_T_isWeilDatum_complexConjugate_of_negHermitianSpace
-- name    : GlobalTheory.T.isWeilDatum_complexConjugate_of_negHermitianSpace
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T22:24:09.045593+00:00
-- url     : https://prove2.me/theorems/7dded7c4-471c-556e-8bcd-aa5983ba5e17
-- title:
--   T: is Weil Datum complex Conjugate of neg Hermitian Space
-- statement:
--   The T construction uses the is Weil Datum complex Conjugate of neg Hermitian Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsWeilDatumComplexConjugateOfNegHermitianSpaceStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsWeilDatumComplexConjugateOfNegHermitianSpaceStatement.lean#L13-L14

import Mathlib
import Definitions.hex_a4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsWeilDatumComplexConjugateOfNegHermitianSpace
import Mathlib
import Definitions.hex_24.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjRepApply
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsWeilDatumComplexConjugateOfNegHermitianSpaceStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isWeilDatum_complexConjugate_of_negHermitianSpace : ∀ {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle) (ω : GlobalTheory.Grid.WRep S T), GlobalTheory.Grid.IsWeil ψ true S T χS χT ω → IsWeilDatumO ψ S T χS⁻¹ χT⁻¹ (GlobalTheory.AdjTr.conjRep ω) := by sorry
