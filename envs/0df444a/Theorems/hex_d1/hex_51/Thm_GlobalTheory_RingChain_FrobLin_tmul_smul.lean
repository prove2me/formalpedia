-- Prove2me | Theorems.hex_d1.hex_51.Thm_GlobalTheory_RingChain_FrobLin_tmul_smul
-- name    : GlobalTheory.RingChain.FrobLin.tmul_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:06:53.000468+00:00
-- url     : https://prove2.me/theorems/d151b3bd-35f1-549f-841e-3300cef7e6dd
-- title:
--   Frob Lin: tmul smul
-- statement:
--   The Frob Lin construction uses the tmul smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrob.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrob.lean#L34-L44

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.FrobLin
variable {A : Type} [CommRing A]
variable {p q : ℕ} {M N N' : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']

theorem GlobalTheory.RingChain.FrobLin.tmul_smul (f : A →+* A ⧸ Ideal.span {(p : A)}) (hf : ∀ a, f a = Ideal.Quotient.mk _ (a ^ q)) (a b : A) (x : M) :
    ((Ideal.Quotient.mk _ b : A ⧸ Ideal.span {(p : A)}) ⊗ₜ[A, f] (a • x) :
      (ModuleCat.extendScalars f).obj (ModuleCat.of A M)) =
      (Ideal.Quotient.mk _ (a ^ q * b) : A ⧸ Ideal.span {(p : A)}) ⊗ₜ[A, f] x := by sorry
