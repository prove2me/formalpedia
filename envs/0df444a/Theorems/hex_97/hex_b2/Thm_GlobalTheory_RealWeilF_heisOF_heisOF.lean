-- Prove2me | Theorems.hex_97.hex_b2.Thm_GlobalTheory_RealWeilF_heisOF_heisOF
-- name    : GlobalTheory.RealWeilF.heisOF_heisOF
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:59:48.224685+00:00
-- url     : https://prove2.me/theorems/97b2dd7f-2a05-5dd0-8ad7-66eafc1bb945
-- title:
--   Real Weil F: heis OF heis OF
-- statement:
--   The Real Weil F construction uses the heis OF heis OF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTopologicalRingAE.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTopologicalRingAE.lean#L73-L79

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
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {xi0 : E}
variable {ψ : AddChar (AF F) ℂ}

theorem GlobalTheory.RealWeilF.heisOF_heisOF (w w' : WOF F E nS nT) (f : WOF F E nS nT → ℂ) :
    heisOF σ JS JT xi0 ψ w (heisOF σ JS JT xi0 ψ w' f) =
      ψ (symplOHF σ JS JT xi0 w w') • heisOF σ JS JT xi0 ψ (w + w') f := by sorry
