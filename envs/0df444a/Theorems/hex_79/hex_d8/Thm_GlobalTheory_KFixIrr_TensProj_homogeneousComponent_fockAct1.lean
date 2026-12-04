-- Prove2me | Theorems.hex_79.hex_d8.Thm_GlobalTheory_KFixIrr_TensProj_homogeneousComponent_fockAct1
-- name    : GlobalTheory.KFixIrr.TensProj.homogeneousComponent_fockAct1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:09:50.374712+00:00
-- url     : https://prove2.me/theorems/79d82866-3aa9-51a3-a005-f02964eafa07
-- title:
--   Tens Proj: homogeneous Component fock Act1
-- statement:
--   The Tens Proj construction uses the homogeneous Component fock Act1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterPartTensorSpan.lean#L98-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterPartTensorSpan.lean#L98-L109

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPlaceActionInjective
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.TensProj
open MvPolynomial Formalism.BasicNotions.TH

theorem GlobalTheory.KFixIrr.TensProj.homogeneousComponent_fockAct1 {P Q R S : ℕ} (X : Mat P Q) (hX : IsKC X) (n : ℕ) (f : Pol P Q R S) :
    homogeneousComponent n (fockAct1 P Q R S X f) = fockAct1 P Q R S X (homogeneousComponent n f) := by sorry
