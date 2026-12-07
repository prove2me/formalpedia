-- Prove2me | Theorems.hex_6d.hex_3c.Thm_GlobalTheory_ThetaFibMax_derivOp_eq
-- name    : GlobalTheory.ThetaFibMax.derivOp_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:38:25.668575+00:00
-- url     : https://prove2.me/theorems/6d3cf651-b312-5f95-83c6-f282d70754ef
-- title:
--   Theta Fib Max: deriv Op eq
-- statement:
--   The Theta Fib Max construction uses the deriv Op eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivOpSpec.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivOpSpec.lean#L47-L49

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_86.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivOpSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFibMax
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {α : Type} (D : Submodule ℂ (α → ℂ)) (T : ℝ → Module.End ℂ (α → ℂ))
variable {D T}

theorem GlobalTheory.ThetaFibMax.derivOp_eq (hex : ∀ Φ ∈ D, ∃ Φ₁ ∈ D, ∀ x, HasDerivAt (fun t => T t Φ x) (Φ₁ x) 0) (Φ : D) (Ψ : α → ℂ)
    (h : ∀ x, HasDerivAt (fun t => T t Φ.1 x) (Ψ x) 0) : ((derivOp D T hex Φ : D) : α → ℂ) = Ψ := by sorry
