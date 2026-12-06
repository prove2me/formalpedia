-- Prove2me | Theorems.hex_4d.hex_a2.Thm_GlobalTheory_ArchSchB_TensForm_hTens_vmv_right
-- name    : GlobalTheory.ArchSchB.TensForm.hTens_vmv_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T22:39:01.630302+00:00
-- url     : https://prove2.me/theorems/4da2ee33-2622-5fb5-810a-0f64a0a3e101
-- title:
--   Tens Form: h Tens vmv right
-- statement:
--   The Tens Form construction uses the h Tens vmv right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HTensVmvLeft.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HTensVmvLeft.lean#L16-L26

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensVmvLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open GlobalTheory.WeilM
open GlobalTheory GlobalTheory.ArchSchB GlobalTheory.ArchSchB.TensForm
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A) {α β : Type} [Fintype α] [Fintype β]
  (JA : Matrix α α A) (JB : Matrix β β A)

theorem GlobalTheory.ArchSchB.TensForm.hTens_vmv_right (x : Matrix α β A) (u : α → A) (a : β → A) :
    hTens c JA JB x (Matrix.vecMulVec u a) =
      ∑ i, ∑ j, x i j * (∑ k, JA i k * c (u k)) * (∑ l, JB j l * c (a l)) := by sorry
