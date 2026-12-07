-- Prove2me | Theorems.hex_ac.hex_cf.Thm_GlobalTheory_SWInt_existsUnique_isNormN
-- name    : GlobalTheory.SWInt.existsUnique_isNormN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:13:40.224563+00:00
-- url     : https://prove2.me/theorems/accf4d87-d8fc-5bf9-876b-91a8d5a67acf
-- title:
--   SWInt: exists Unique is Norm N
-- statement:
--   The SWInt construction uses the exists Unique is Norm N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DetNeZeroOfIsWittBasis.lean#L157-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DetNeZeroOfIsWittBasis.lean#L157-L175

import Mathlib
import Definitions.hex_4d.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsotropicComplGram
import Definitions.hex_6d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomain
import Definitions.hex_14.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalRationalTranslate
import Definitions.hex_7f.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetNeZeroOfIsWittBasis
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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

theorem GlobalTheory.SWInt.existsUnique_isNormN (hcm : IsCMExt F E σ) {J : Matrix (Fin n) (Fin n) E} {l : E} (hl : l ≠ 0)
    (hJ : ∀ i j, σ ((l⁻¹ • J) j i) = -(l⁻¹ • J) i j) (hdet : J.det ≠ 0) (h₂ : J₂ = dblGram finSumFinEquiv J) :
    ∃! νN : Measure (unipN σ J₂), IsNormN σ νN := by sorry
