-- Prove2me | Theorems.hex_d3.hex_6b.Thm_GlobalTheory_AdelicFactorial_tendsto_factorial_finiteAdele
-- name    : GlobalTheory.AdelicFactorial.tendsto_factorial_finiteAdele
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:37:51.732438+00:00
-- url     : https://prove2.me/theorems/d36bbf6c-c5c0-5c02-8b75-ed31da220a72
-- title:
--   Adelic Factorial: tendsto factorial finite Adele
-- statement:
--   The Adelic Factorial construction uses the tendsto factorial finite Adele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsPosNatMemOpenAdeleSubgroup.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsPosNatMemOpenAdeleSubgroup.lean#L30-L41

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
open NumberField IsDedekindDomain Filter Topology
open GlobalTheory GlobalTheory.AdelicFactorial

theorem GlobalTheory.AdelicFactorial.tendsto_factorial_finiteAdele (F : Type) [Field F] [NumberField F] :
    Tendsto (fun n : ℕ => ((n.factorial : ℕ) : FiniteAdeleRing (𝓞 F) F)) atTop (𝓝 0) := by sorry
