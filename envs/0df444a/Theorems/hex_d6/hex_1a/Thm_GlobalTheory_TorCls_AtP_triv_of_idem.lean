-- Prove2me | Theorems.hex_d6.hex_1a.Thm_GlobalTheory_TorCls_AtP_triv_of_idem
-- name    : GlobalTheory.TorCls.AtP.triv_of_idem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:25:19.517688+00:00
-- url     : https://prove2.me/theorems/d61a9c7b-e61c-526f-a122-44e3023e4d9b
-- title:
--   At P: triv of idem
-- statement:
--   The At P construction uses the triv of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQrOneBijective.lean#L153-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQrOneBijective.lean#L153-L182

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_65.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQrOneBijective
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.AtP

theorem GlobalTheory.TorCls.AtP.triv_of_idem {R : Type*} [Ring R] (σ : R →+* Rᵐᵒᵖ) (e B Bi : R) (he : ∀ z, e * z = z * e)
    (hee : e * e = e) (hσe : (σ e).unop = 1 - e) (hB : (σ B).unop = B) (hBi : B * Bi = 1) (hBi' : Bi * B = 1) :
    (e + (1 - e) * B) * (e + (1 - e) * Bi) = 1 ∧ (e + (1 - e) * Bi) * (e + (1 - e) * B) = 1 ∧
      (e + (1 - e) * B) * (σ (e + (1 - e) * B)).unop = B := by sorry
