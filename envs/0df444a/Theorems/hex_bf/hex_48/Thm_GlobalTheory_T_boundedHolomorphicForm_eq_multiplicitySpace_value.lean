-- Prove2me | Theorems.hex_bf.hex_48.Thm_GlobalTheory_T_boundedHolomorphicForm_eq_multiplicitySpace_value
-- name    : GlobalTheory.T.boundedHolomorphicForm_eq_multiplicitySpace_value
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T22:54:21.589408+00:00
-- url     : https://prove2.me/theorems/bf488de9-587e-52ec-8d37-ab6a99d0f615
-- title:
--   T: bounded Holomorphic Form eq multiplicity Space value
-- statement:
--   The T construction uses the bounded Holomorphic Form eq multiplicity Space value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedHolomorphicFormEqMultiplicitySpaceValueStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedHolomorphicFormEqMultiplicitySpaceValueStatement.lean#L8-L9

import Mathlib
import Definitions.hex_30.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedHolomorphicFormEqMultiplicitySpaceValue
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_b9.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedHolomorphicFormEqMultiplicitySpaceValueStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.boundedHolomorphicForm_eq_multiplicitySpace_value : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (w : D.what₂.Tau → Fin V.rank → ℤ) (v : M.Vec), IsInfFam θ → HolShape M → WtIs M w → IsExtVec M v → (∃ μ 𝓕, FinPair V μ 𝓕) → ∀ (J : Set (GA D V)) (χ φ : GA D V → ℂ), J ⊆ (GfC V : Set (GA D V)) → HolForm θ M w J χ φ → ZCusp V φ → ∃ T : MMap M, IsMultMap θ M J χ T ∧ T v = φ := by sorry
