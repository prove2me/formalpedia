-- Prove2me | Theorems.hex_6c.hex_fe.Thm_GlobalTheory_HolDict_TorusLaw_oneP_eq
-- name    : GlobalTheory.HolDict.TorusLaw.oneP_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:52:24.356274+00:00
-- url     : https://prove2.me/theorems/6cfe2eac-a3ce-590b-97dc-80246d06c74d
-- title:
--   Torus Law: one P eq
-- statement:
--   The Torus Law construction uses the one P eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusLawOfKilled.lean#L172-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusLawOfKilled.lean#L172-L197

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_6d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLawOfKilled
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
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.TorusLaw
variable {n : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Hm : ι → Mt n} {q : ι → ℕ} {x₀ : ι → Mt n} {w : ι → Fin n → ℤ}
omit [Fintype ι]

theorem GlobalTheory.HolDict.TorusLaw.oneP_eq (h : ∀ τ, OrthFr (Hm τ) (q τ) (x₀ τ)) (τ : ι) (a : Fin n) (t : ℝ) :
    (Pi.mulSingle τ (NormedSpace.exp (t • cd (x₀ τ) (Pi.single a (-Complex.I)))) : ι → Mt n) =
      torEl x₀ (Pi.single τ (Pi.single a (-t))) := by sorry
