-- Prove2me | Theorems.hex_8a.hex_57.Thm_GlobalTheory_commute_of_countable_commutators_exp
-- name    : GlobalTheory.commute_of_countable_commutators_exp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:53:29.060156+00:00
-- url     : https://prove2.me/theorems/8a57911c-fca6-531b-8beb-5f699a9df05a
-- title:
--   Global Theory: commute of countable commutators exp
-- statement:
--   The Global Theory construction uses the commute of countable commutators exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralOfCountableCommutatorsUnitary.lean#L11-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralOfCountableCommutatorsUnitary.lean#L11-L48

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_51.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOfCountableCommutatorsUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
open scoped Matrix.Norms.Operator

theorem GlobalTheory.commute_of_countable_commutators_exp {n : ℕ} (X a : Matrix (Fin n) (Fin n) ℂ)
    (S : Set (Matrix (Fin n) (Fin n) ℂ)) (ha : IsUnit a.det) (hS : S.Countable)
    (h : ∀ t : ℝ, NormedSpace.exp (t • X) * a * NormedSpace.exp (-(t • X)) * a⁻¹ ∈ S) :
    X * a = a * X := by sorry
