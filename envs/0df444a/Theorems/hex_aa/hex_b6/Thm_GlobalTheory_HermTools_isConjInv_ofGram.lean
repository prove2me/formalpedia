-- Prove2me | Theorems.hex_aa.hex_b6.Thm_GlobalTheory_HermTools_isConjInv_ofGram
-- name    : GlobalTheory.HermTools.isConjInv_ofGram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:00:30.161132+00:00
-- url     : https://prove2.me/theorems/aab63002-65a4-5d2b-9ee5-76fc84d15fca
-- title:
--   Herm Tools: is Conj Inv of Gram
-- statement:
--   The Herm Tools construction uses the is Conj Inv of Gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LinearIndependentBasisCoords.lean#L139-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LinearIndependentBasisCoords.lean#L139-L142

import Mathlib
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_b3.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentBasisCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HermTools
open ReciprocityTheory.GeometryOfNumbersTheory Matrix NumberField
open scoped ComplexOrder ComplexConjugate
variable {K E : Type*} [Field K] [Field E] {V V' : Type*} [AddCommGroup V] [Module K V]

theorem GlobalTheory.HermTools.isConjInv_ofGram {n : Type*} [Fintype n] (b : Module.Basis n K V) {G : (K →+* ℂ) → Matrix n n ℂ}
    (hG : ∀ σ, (G σ).PosDef) (hc : ∀ σ i j, G (ComplexEmbedding.conjugate σ) i j = conj (G σ i j)) :
    (ofGram b G hG).IsConjInv := by sorry
