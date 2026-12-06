-- Prove2me | Theorems.hex_b6.hex_df.Thm_GlobalTheory_EisCTMid_rep_ht
-- name    : GlobalTheory.EisCTMid.rep_ht
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:17:23.831484+00:00
-- url     : https://prove2.me/theorems/b6dffd91-2d83-5739-8e2e-1c61ba06f50e
-- title:
--   Eis CTMid: rep ht
-- statement:
--   The Eis CTMid construction uses the rep ht property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinConstantTermRationalUnipotent.lean#L136-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinConstantTermRationalUnipotent.lean#L136-L142

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_39.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinConstantTermRationalUnipotent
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
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
open GlobalTheory GlobalTheory.EisCTMid
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {x : Matrix (Fin n) (Fin 1) E} {T : Set (ratPts σ J)}

theorem GlobalTheory.EisCTMid.rep_ht {L : Submodule (𝓞 E) (Fin n → E)} {a : GL (Fin n) (AF F ⊗[F] E)} {h : GAd σ J → ℝ}
    (hI : IsIwaHtG σ J x L a h) (hx : x ≠ 0) (hT : GlobalTheory.EisCT.IsTransv σ J x T) (μ t : ratPts σ J) (g : GAd σ J) :
    h ((t : GAd σ J) * ((μ : GAd σ J) * g)) = h ((rep hT (t * μ) : GAd σ J) * g) := by sorry
