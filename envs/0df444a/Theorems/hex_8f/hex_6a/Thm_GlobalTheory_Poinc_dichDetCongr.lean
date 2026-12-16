-- Prove2me | Theorems.hex_8f.hex_6a.Thm_GlobalTheory_Poinc_dichDetCongr
-- name    : GlobalTheory.Poinc.dichDetCongr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:07:53.333487+00:00
-- url     : https://prove2.me/theorems/8f6ad44d-fff8-5575-992f-18b284f28476
-- title:
--   Poinc: dich Det Congr
-- statement:
--   The Poinc construction uses the dich Det Congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CongruentTupleUnimodularImageOrLarge.lean#L43-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CongruentTupleUnimodularImageOrLarge.lean#L43-L67

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_bf.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSqMulPowLeProdBilinFormLatticeBasisStatement
import Definitions.hex_11.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruentTupleUnimodularImageOrLarge
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc

theorem GlobalTheory.Poinc.dichDetCongr {X₀ X : Type} [AddCommGroup X₀] [Module.Free ℤ X₀] [Module.Finite ℤ X₀] [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (N : ℕ) (ε : X ≃ₗ[ℤ] X₀) (g k : X₀ →ₗ[ℤ] X)
    (h : ∀ x, CongMod N (g x) (k x)) :
    (N : ℤ) ∣ LinearMap.det (ε.toLinearMap ∘ₗ g) - LinearMap.det (ε.toLinearMap ∘ₗ k) := by sorry
