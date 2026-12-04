-- Prove2me | Theorems.hex_5f.hex_b1.Thm_GlobalTheory_DblVacFlip_idem_conj_cols
-- name    : GlobalTheory.DblVacFlip.idem_conj_cols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:42:59.233528+00:00
-- url     : https://prove2.me/theorems/5fb197fd-35e6-532d-a40b-3c6180ee07bc
-- title:
--   Dbl Vac Flip: idem conj cols
-- statement:
--   The Dbl Vac Flip construction uses the idem conj cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDiagOneNegOneConjAntidiagonalStabilizerMem.lean#L70-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDiagOneNegOneConjAntidiagonalStabilizerMem.lean#L70-L79

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_d7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOneNegOneConjAntidiagonalStabilizerMem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacFlip
open GlobalTheory.DblVac
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.DblVacFlip.idem_conj_cols {e : R} (he : e * e = e) (N Q : Matrix ι ι A) (D Ac : Matrix ι κ A) (T : Matrix κ κ A)
    (hND : N ⬝ₘ D = Ac) (hNA : N ⬝ₘ Ac = D) (hQ : (1 - e) • Q = (1 - e) • (1 : Matrix ι ι A))
    (hQA : Q ⬝ₘ Ac = Ac ⬝ₘ T) :
    (((1 - e) • (1 : Matrix ι ι A) + e • N) * Q * ((1 - e) • (1 : Matrix ι ι A) + e • N)) ⬝ₘ D =
      D ⬝ₘ ((1 - e) • (1 : Matrix κ κ A) + e • T) := by sorry
