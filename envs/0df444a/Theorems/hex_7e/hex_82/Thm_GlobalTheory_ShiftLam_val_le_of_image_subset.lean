-- Prove2me | Theorems.hex_7e.hex_82.Thm_GlobalTheory_ShiftLam_val_le_of_image_subset
-- name    : GlobalTheory.ShiftLam.val_le_of_image_subset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:47:13.704161+00:00
-- url     : https://prove2.me/theorems/7e82c2ff-70fd-4785-a9f4-3179e6ecb65b
-- title:
--   Shift Lam: val le of image subset
-- statement:
--   The Shift Lam construction uses the val le of image subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrAlphaDeterminantValuation.lean#L36-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrAlphaDeterminantValuation.lean#L36-L49

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_52.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantProductOrdersStatement
import Definitions.hex_18.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantFrameRankStatement
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrderStatement
import Definitions.hex_33.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisQuotientLatticeEigenStatement
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonicalStatement
import Definitions.hex_e0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.ShiftLam

theorem GlobalTheory.ShiftLam.val_le_of_image_subset {C O W : Type} [Field C] [CommRing O] [Algebra O C]
    [AddCommGroup W] [Module C W] [Module O W] [IsScalarTower O C W]
    (v : Valuation C NNReal) (hv : v.Integers O) {e : W} (he : e ≠ 0) {μ l : C}
    (H : (fun w => l • w) '' (Submodule.span O {e} : Set W) ⊆
      (fun w => μ • w) '' (Submodule.span O {e} : Set W)) :
    v l ≤ v μ := by sorry
