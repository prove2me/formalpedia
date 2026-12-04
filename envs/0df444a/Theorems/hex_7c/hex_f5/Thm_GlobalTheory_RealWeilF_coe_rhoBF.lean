-- Prove2me | Theorems.hex_7c.hex_f5.Thm_GlobalTheory_RealWeilF_coe_rhoBF
-- name    : GlobalTheory.RealWeilF.coe_rhoBF
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T14:59:50.750353+00:00
-- url     : https://prove2.me/theorems/7cf58b76-3af3-5b6c-8a83-c8efefea7c42
-- title:
--   Real Weil F: coe rho BF
-- statement:
--   The Real Weil F construction uses the coe rho BF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTopologicalRingAE.lean#L118-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTopologicalRingAE.lean#L118-L119

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix BoundedContinuousFunction
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix
open GlobalTheory GlobalTheory.RealWeilF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.RealWeil
variable (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E) (xi0 : E)
  (ψ : AddChar (AF F) ℂ)
variable {σ JS JT xi0 ψ}

theorem GlobalTheory.RealWeilF.coe_rhoBF (hψ : IsCharAF F ψ) (w : WOF F E nS nT) (f : BBF σ JS JT xi0 ψ) :
    ((rhoBF σ JS JT xi0 ψ hψ w f).1 : WOF F E nS nT → ℂ) = heisOF σ JS JT xi0 ψ w f.1 := by sorry
