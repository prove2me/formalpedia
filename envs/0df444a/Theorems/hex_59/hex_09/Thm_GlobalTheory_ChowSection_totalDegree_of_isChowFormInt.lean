-- Prove2me | Theorems.hex_59.hex_09.Thm_GlobalTheory_ChowSection_totalDegree_of_isChowFormInt
-- name    : GlobalTheory.ChowSection.totalDegree_of_isChowFormInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:33:44.609044+00:00
-- url     : https://prove2.me/theorems/59092ac8-fb6b-5f4e-aa39-21e83b17acce
-- title:
--   Chow Section: total Degree of is Chow Form Int
-- statement:
--   The Chow Section construction uses the total Degree of is Chow Form Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowMultiplicityDvdFixFirstBlock.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowMultiplicityDvdFixFirstBlock.lean#L15-L19

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_67.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormIntExistsAndChowFormExists
import Definitions.hex_65.hex_54.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_AlgebraMapBaseMemMaximalIdealIff
import Definitions.hex_67.hex_c0.Def_ReciprocityTheory_SemistableReduction_DetSubtypeCompAssociatedProd
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents
import Definitions.hex_7e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowMultiplicityDvdFixFirstBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
open GlobalTheory GlobalTheory.ChowSection

theorem GlobalTheory.ChowSection.totalDegree_of_isChowFormInt {k : Type} [Field k] {N e d : ℕ}
    {Q : Ideal (MvPolynomial (Fin N) k)} {g : MvPolynomial (Fin (e + 1) × Fin N) k}
    (h : IsChowFormInt Q e d g) : g.totalDegree = (e + 1) * d := by sorry
