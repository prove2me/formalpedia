-- Prove2me | Theorems.hex_5d.hex_c1.Thm_P2M_GlobalTheory_EtC_CupFlip_ev_sub__6ed3ecdd71be
-- name    : P2M_GlobalTheory_EtC_CupFlip_ev_sub__6ed3ecdd71be
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T01:32:25.178421+00:00
-- url     : https://prove2.me/theorems/5dc1f683-b125-55bb-9ebd-27bab1bfad2b
-- title:
--   P2 M Global Theory Et C Cup Flip ev sub  6ed3ecdd71be: P2 M Global Theory Et C Cup Flip ev sub  6ed3ecdd71be
-- statement:
--   The P2 M Global Theory Et C Cup Flip ev sub  6ed3ecdd71be construction uses the P2 M Global Theory Et C Cup Flip ev sub  6ed3ecdd71be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CupGradedCommOfIsFlip.lean#L186-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CupGradedCommOfIsFlip.lean#L186-L188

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

theorem P2M_GlobalTheory_EtC_CupFlip_ev_sub__6ed3ecdd71be {R : Type} [CommRing R] {E : Spc} {I : Cx R} {n : ℤ} (a b : Cochain ((chains R).obj E) I n) (p : ℕ) (s : ℤ)
    (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) : ev (a - b) p s h U x = ev a p s h U x - ev b p s h U x := by sorry

alias «GlobalTheory».«EtC».«CupFlip».«ev_sub'» := P2M_GlobalTheory_EtC_CupFlip_ev_sub__6ed3ecdd71be
