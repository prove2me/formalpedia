-- Prove2me | Theorems.hex_a1.hex_38.Thm_GlobalTheory_GLq_isCuspOf_label_unique
-- name    : GlobalTheory.GLq.isCuspOf_label_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:41:37.739367+00:00
-- url     : https://prove2.me/theorems/a138a245-00e3-5338-95ec-b5d99d04294f
-- title:
--   GLq: is Cusp Of label unique
-- statement:
--   The GLq construction uses the is Cusp Of label unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspidalCharacterLabelUniqueGLn.lean#L263-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspidalCharacterLabelUniqueGLn.lean#L263-L273

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_01.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeCardMulCardSupport
import Definitions.hex_f0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardProperSubfieldElementsLt
import Definitions.hex_20.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIrreducibleCharpolyMemRootsBar
import Definitions.hex_c0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharacterLabelUniqueGLn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq

theorem GlobalTheory.GLq.isCuspOf_label_unique : ∀ (g : ℕ) [Fact g.Prime] (L : LabelDatum g), 5 ≤ g → ∀ (d : ℕ)
    (P P' : (ZMod g)[X]) (χ χ' : Gn g d → ℂ), IsCuspOf L P χ →
      (IsCuspOf L P' χ → P = P') ∧ (Green → IsCuspOf L P χ' → χ = χ') := by sorry
