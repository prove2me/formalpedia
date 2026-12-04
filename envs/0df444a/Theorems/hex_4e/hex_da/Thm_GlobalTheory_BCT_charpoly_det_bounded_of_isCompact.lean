-- Prove2me | Theorems.hex_4e.hex_da.Thm_GlobalTheory_BCT_charpoly_det_bounded_of_isCompact
-- name    : GlobalTheory.BCT.charpoly_det_bounded_of_isCompact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:36:53.468213+00:00
-- url     : https://prove2.me/theorems/4eda43ac-c098-5aa2-92ed-fb9fdd39bea9
-- title:
--   BCT: charpoly det bounded of is Compact
-- statement:
--   The BCT construction uses the charpoly det bounded of is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyCoeffDetInvValuationBoundedOfIsCompactGL.lean#L62-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyCoeffDetInvValuationBoundedOfIsCompactGL.lean#L62-L89

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_07.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyCoeffDetInvValuationBoundedOfIsCompactGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory GlobalTheory.BCT
open GlobalTheory.CptBound

theorem GlobalTheory.BCT.charpoly_det_bounded_of_isCompact : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E)
    (C : Set (GLw n w)), IsCompact C → ∃ γ : WithZero (Multiplicative ℤ), ∀ y ∈ C,
      (∀ k, Valued.v (y.val.charpoly.coeff k) ≤ γ) ∧ Valued.v (y⁻¹ : GLw n w).val.det ≤ γ := by sorry
