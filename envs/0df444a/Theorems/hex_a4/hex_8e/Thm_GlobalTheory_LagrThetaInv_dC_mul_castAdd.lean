-- Prove2me | Theorems.hex_a4.hex_8e.Thm_GlobalTheory_LagrThetaInv_dC_mul_castAdd
-- name    : GlobalTheory.LagrThetaInv.dC_mul_castAdd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:32:54.928066+00:00
-- url     : https://prove2.me/theorems/a48e316d-32a0-5975-8ecd-88c0312dd32e
-- title:
--   Lagr Theta Inv: d C mul cast Add
-- statement:
--   The Lagr Theta Inv construction uses the d C mul cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrIntRhoInv.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrIntRhoInv.lean#L29-L31

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrIntRhoInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.LagrThetaInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LagrThetaInv.dC_mul_castAdd {R : Type} [CommRing R] {n m : ℕ} (a : Matrix (Fin n) (Fin m) R) (p : Fin n) (j : Fin m) :
    (dC R n * a) (Fin.castAdd n p) j = a p j := by sorry
