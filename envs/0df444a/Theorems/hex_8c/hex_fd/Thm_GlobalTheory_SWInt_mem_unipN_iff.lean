-- Prove2me | Theorems.hex_8c.hex_fd.Thm_GlobalTheory_SWInt_mem_unipN_iff
-- name    : GlobalTheory.SWInt.mem_unipN_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:12:43.974382+00:00
-- url     : https://prove2.me/theorems/8cfd12d5-0627-5eb5-8397-fe61a51470ba
-- title:
--   SWInt: mem unip N iff
-- statement:
--   The SWInt construction uses the mem unip N iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DetNeZeroOfIsWittBasis.lean#L25-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DetNeZeroOfIsWittBasis.lean#L25-L48

import Mathlib
import Definitions.hex_4d.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsotropicComplGram
import Definitions.hex_6d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomain
import Definitions.hex_14.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalRationalTranslate
import Definitions.hex_7f.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetNeZeroOfIsWittBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open Formalism.UG (cT)
open GlobalTheory GlobalTheory.SWInt
open GlobalTheory.SWLit GlobalTheory.SWWeil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E}
omit [NumberField E]

theorem GlobalTheory.SWInt.mem_unipN_iff (g : UA σ J₂) : g ∈ unipN σ J₂ ↔ (mat g - 1) * blockColumnMatrix (1 : Matrix (Fin n) (Fin n) (AE F E)) 1 = 0 := by sorry
