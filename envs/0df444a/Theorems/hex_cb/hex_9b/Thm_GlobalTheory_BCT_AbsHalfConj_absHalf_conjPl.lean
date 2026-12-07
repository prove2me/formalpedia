-- Prove2me | Theorems.hex_cb.hex_9b.Thm_GlobalTheory_BCT_AbsHalfConj_absHalf_conjPl
-- name    : GlobalTheory.BCT.AbsHalfConj.absHalf_conjPl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:46:11.38004+00:00
-- url     : https://prove2.me/theorems/cb9b394d-49c0-5357-9515-9760eccd38b4
-- title:
--   Abs Half Conj: abs Half conj Pl
-- statement:
--   The Abs Half Conj construction uses the abs Half conj Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfConjugatePlaceEq.lean#L22-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfConjugatePlaceEq.lean#L22-L42

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_b1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorEqProductAbove
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfConjugatePlaceEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.AbsHalfConj

theorem GlobalTheory.BCT.AbsHalfConj.absHalf_conjPl : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w u : Pl E), u ≠ w → u.under (𝓞 (maximalRealSubfield E)) = w.under (𝓞 (maximalRealSubfield E)) → ∀ x : E, absHalf u (algebraMap E (u.adicCompletion E) x) = absHalf w (algebraMap E (w.adicCompletion E) (IsCMField.complexConj E x)) := by sorry
