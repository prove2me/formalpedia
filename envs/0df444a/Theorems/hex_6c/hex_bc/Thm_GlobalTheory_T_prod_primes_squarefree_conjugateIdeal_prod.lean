-- Prove2me | Theorems.hex_6c.hex_bc.Thm_GlobalTheory_T_prod_primes_squarefree_conjugateIdeal_prod
-- name    : GlobalTheory.T.prod_primes_squarefree_conjugateIdeal_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:41:01.136679+00:00
-- url     : https://prove2.me/theorems/6cbc985e-ee1e-598b-b620-9dac30cae6b1
-- title:
--   T: prod primes squarefree conjugate Ideal prod
-- statement:
--   The T construction uses the prod primes squarefree conjugate Ideal prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdPrimesSquarefreeConjugateIdealProdStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdPrimesSquarefreeConjugateIdealProdStatement.lean#L14-L15

import Mathlib
import Definitions.hex_39.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdPrimesSquarefreeConjugateIdealProd
import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
import Definitions.hex_f5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdPrimesSquarefreeConjugateIdealProdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LiftLevel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prod_primes_squarefree_conjugateIdeal_prod : ∀ (D : D7) (P : Finset (Formalism.L2.DIV.Pl D.host.E)), Squarefree (∏ PP ∈ P, PP.asIdeal) ∧ (∀ PP' : Formalism.L2.DIV.Pl D.host.E, (∏ PP ∈ P, PP.asIdeal) ≤ PP'.asIdeal ↔ PP' ∈ P) ∧ conjI (∏ PP ∈ P, PP.asIdeal) = ∏ PP ∈ P, conjI PP.asIdeal := by sorry
