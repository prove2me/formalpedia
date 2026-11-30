-- Prove2me | Theorems.hex_5e.hex_ff.Thm_GlobalTheory_DetInv_PartShift_mulVec_mulVec_eq_self_of_eigenvector
-- name    : GlobalTheory.DetInv.PartShift.mulVec_mulVec_eq_self_of_eigenvector
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:53:01.078663+00:00
-- url     : https://prove2.me/theorems/5eff80ae-9eb3-45ad-a130-8eaaf64bba4e
-- title:
--   Part Shift: mul Vec mul Vec eq self of eigenvector
-- statement:
--   The Part Shift construction uses the mul Vec mul Vec eq self of eigenvector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqOfInverse.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqOfInverse.lean#L31-L34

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
variable {O : Type} [CommRing O] {K : Type} [CommRing K] [Algebra O K]
  {Γ Λ : Type} [CommRing Γ] [CommRing Λ] {h h' : ℕ}
  {ρ : Γ → Matrix (Fin h) (Fin h) O} {ρ' : Λ → Matrix (Fin h') (Fin h') O}
  {π : Γ →+* Λ} {e : Γ} {P : Matrix (Fin h') (Fin h) O} {I : Matrix (Fin h) (Fin h') O}

theorem GlobalTheory.DetInv.PartShift.mulVec_mulVec_eq_self_of_eigenvector (hIP : I * P = ρ e) (he : π e = 1) (σ : Λ →+* O) (v : Fin h → K)
    (hv : ∀ a, (ρ a).map (algebraMap O K) *ᵥ v = algebraMap O K (σ (π a)) • v) :
    I.map (algebraMap O K) *ᵥ (P.map (algebraMap O K) *ᵥ v) = v := by sorry
