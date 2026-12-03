-- Prove2me | Theorems.hex_b1.hex_a1.Thm_P2M_GlobalTheory_EtC_CupFlip_phi_d__3ce3ab42089a
-- name    : P2M_GlobalTheory_EtC_CupFlip_phi_d__3ce3ab42089a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T01:32:24.452163+00:00
-- url     : https://prove2.me/theorems/b1a1004d-5018-5e1a-919f-dbab3c271101
-- title:
--   P2 M Global Theory Et C Cup Flip phi d  3ce3ab42089a: P2 M Global Theory Et C Cup Flip phi d  3ce3ab42089a
-- statement:
--   The P2 M Global Theory Et C Cup Flip phi d  3ce3ab42089a construction uses the P2 M Global Theory Et C Cup Flip phi d  3ce3ab42089a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CupGradedCommOfIsFlip.lean#L62-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CupGradedCommOfIsFlip.lean#L62-L75

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_50.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupGradedCommOfIsFlip
import Theorems.hex_2c.hex_89.Thm_P2M_UpperTheory_Reformulated_B_AlternatingSumZero_alt_sum_zero__63f680df5f4c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupFlip
open GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R] {I J K : Cx R} (μ : Pair I J K) {E : Spc} {U : Scheme.{0}} {n m : ℤ}
variable (a : Cochain ((chains R).obj E) I n) (b : Cochain ((chains R).obj E) J m)

theorem P2M_GlobalTheory_EtC_CupFlip_phi_d__3ce3ab42089a (w : ℤ) {N : ℕ} (x : Sx E N U) (p r : ℕ) (a' : SimplexCategory.mk p ⟶ SimplexCategory.mk N)
    (b' : SimplexCategory.mk r ⟶ SimplexCategory.mk N) :
    phi μ a b w x (Pr.d₁ ⟨p, r, a', b'⟩) = sg (m * p + m) • bdL (pv μ a b w) p r (x.along a') (x.along b') := by sorry

alias «GlobalTheory».«EtC».«CupFlip».«phi_d₁» := P2M_GlobalTheory_EtC_CupFlip_phi_d__3ce3ab42089a
