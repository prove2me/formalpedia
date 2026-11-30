-- Prove2me | Theorems.hex_79.hex_d3.Thm_GlobalTheory_DetInv_PartShift_eig_IP
-- name    : GlobalTheory.DetInv.PartShift.eig_IP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:31:17.44912+00:00
-- url     : https://prove2.me/theorems/79d366fb-3a7c-48f6-926f-6bb617d70ac6
-- title:
--   Part Shift: eig IP
-- statement:
--   The Part Shift construction uses the eig IP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqOfInverse.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqOfInverse.lean#L76-L81

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_ba.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.PartShift
variable {O : Type} [CommRing O] (C : Type) [Field C] [Algebra O C]
  {Γ Λ : Type} [CommRing Γ] [CommRing Λ] {h h' : ℕ}
  {ρ : Γ → Matrix (Fin h) (Fin h) O} {ρ' : Λ → Matrix (Fin h') (Fin h') O}
  {π : Γ →+* Λ} {e : Γ} {P : Matrix (Fin h') (Fin h) O} {I : Matrix (Fin h) (Fin h') O}

theorem GlobalTheory.DetInv.PartShift.eig_IP (hIP : I * P = ρ e) (he : π e = 1) (σ : Λ →+* O) {v : Fin h → C}
    (hv : v ∈ eig C ρ (σ.comp π)) :
    Matrix.toLin' (I.map (algebraMap O C)) (Matrix.toLin' (P.map (algebraMap O C)) v) = v := by sorry
