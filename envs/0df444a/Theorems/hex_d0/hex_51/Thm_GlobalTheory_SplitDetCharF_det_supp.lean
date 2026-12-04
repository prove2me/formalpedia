-- Prove2me | Theorems.hex_d0.hex_51.Thm_GlobalTheory_SplitDetCharF_det_supp
-- name    : GlobalTheory.SplitDetCharF.det_supp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:12:28.855629+00:00
-- url     : https://prove2.me/theorems/d0516b54-1921-5f64-bcb8-00044c8941d7
-- title:
--   Split Det Char F: det supp
-- statement:
--   The Split Det Char F construction uses the det supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHalfAbstract.lean#L294-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHalfAbstract.lean#L294-L296

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_73.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebra
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SplitDetCharF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.SplitDetCharF.det_supp {e : AEF F E} {g : GAF σ J} (hg : SuppAtF σ e J g) :
    (1 - (e + cAF σ e)) * ((mtF σ J g).det - 1) = 0 := by sorry
