-- Prove2me | Theorems.hex_ba.hex_c1.Thm_GlobalTheory_FormalInv_Fib_fibMap_str
-- name    : GlobalTheory.FormalInv.Fib.fibMap_str
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:45:23.449425+00:00
-- url     : https://prove2.me/theorems/bac197bc-ecb9-5b85-82a3-286ff6b47080
-- title:
--   Fib: fib Map str
-- statement:
--   The Fib construction uses the fib Map str property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CmpBijectiveIff.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CmpBijectiveIff.lean#L42-L48

import Mathlib
import Definitions.hex_40.hex_e2.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_HenselianLocalRingOfIsAdicComplete
import Definitions.hex_51.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__SmoothNearbyCycles_7e48bc9f21529255
import Definitions.hex_18.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmpBijectiveIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.FormalInv GlobalTheory.FormalInv.Fib
variable {O : Type} [CommRing O] (Ω : Type) [Field Ω] [Algebra O Ω]

theorem GlobalTheory.FormalInv.Fib.fibMap_str {A : Type} [CommRing A] (g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of O)) {C B : Type}
    [CommRing C] [Algebra A C] [CommRing B] [Algebra A B] (u : C →ₐ[A] B) :
    fibMap Ω g u ≫ fibStr Ω g C = fibStr Ω g B := by sorry
