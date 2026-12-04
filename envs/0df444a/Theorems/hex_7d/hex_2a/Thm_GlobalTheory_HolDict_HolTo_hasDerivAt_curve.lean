-- Prove2me | Theorems.hex_7d.hex_2a.Thm_GlobalTheory_HolDict_HolTo_hasDerivAt_curve
-- name    : GlobalTheory.HolDict.HolTo.hasDerivAt_curve
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:30:01.513014+00:00
-- url     : https://prove2.me/theorems/7d2a124d-bfe8-583f-8c53-ea5e16457f79
-- title:
--   Hol To: has Deriv At curve
-- statement:
--   The Hol To construction uses the has Deriv At curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmFnAndKilledFnOfHolFn.lean#L253-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmFnAndKilledFnOfHolFn.lean#L253-L274

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmFnAndKilledFnOfHolFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.HolTo
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.HolDict.HolTo.hasDerivAt_curve {P : (ι → Fin n → Fin n → ℂ) → ℂ} (τ : ι) (u x : ι → Mt n) (g : ℝ → Mt n) (X : Mt n)
    (g0 : g 0 = 1) (hg : ∀ a b, HasDerivAt (fun t => g t a b) (X a b) 0)
    (hP : DifferentiableAt ℂ P fun σ a b => (u σ * x σ : Mt n) a b) :
    HasDerivAt (fun t : ℝ => P fun σ => (u σ * (Pi.mulSingle τ (g t) : ι → Mt n) σ * x σ : Mt n))
      (fderiv ℂ P (fun σ => (u σ * x σ : Mt n)) (tang τ u x X)) 0 := by sorry
