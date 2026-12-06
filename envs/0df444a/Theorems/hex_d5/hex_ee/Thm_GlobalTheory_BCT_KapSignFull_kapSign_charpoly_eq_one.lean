-- Prove2me | Theorems.hex_d5.hex_ee.Thm_GlobalTheory_BCT_KapSignFull_kapSign_charpoly_eq_one
-- name    : GlobalTheory.BCT.KapSignFull.kapSign_charpoly_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:47:11.569363+00:00
-- url     : https://prove2.me/theorems/d5ee7047-9830-5ca1-ad63-60662eaf282b
-- title:
--   Kap Sign Full: kap Sign charpoly eq one
-- statement:
--   The Kap Sign Full construction uses the kap Sign charpoly eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSignFullCharpolyEqOne.lean#L22-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSignFullCharpolyEqOne.lean#L22-L51

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_d1.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSignFullCharpolyEqOne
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
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.KapSignFull

theorem GlobalTheory.BCT.KapSignFull.kapSign_charpoly_eq_one : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E),
    (∀ x, Valued.v (cj w x) = Valued.v x) → ∀ γ : GLw n w, kapSign n w γ.val.charpoly γ = 1 := by sorry
