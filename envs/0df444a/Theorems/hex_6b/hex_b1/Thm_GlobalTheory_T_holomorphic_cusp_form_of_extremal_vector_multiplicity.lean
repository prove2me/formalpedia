-- Prove2me | Theorems.hex_6b.hex_b1.Thm_GlobalTheory_T_holomorphic_cusp_form_of_extremal_vector_multiplicity
-- name    : GlobalTheory.T.holomorphic_cusp_form_of_extremal_vector_multiplicity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T21:14:57.118785+00:00
-- url     : https://prove2.me/theorems/6bb16a02-256a-5481-9fad-21405ba8527a
-- title:
--   T: holomorphic cusp form of extremal vector multiplicity
-- statement:
--   The T construction uses the holomorphic cusp form of extremal vector multiplicity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicCuspFormOfExtremalVectorMultiplicityStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicCuspFormOfExtremalVectorMultiplicityStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicCuspFormOfExtremalVectorMultiplicity
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_5a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicCuspFormOfExtremalVectorMultiplicityStatement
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

theorem GlobalTheory.T.holomorphic_cusp_form_of_extremal_vector_multiplicity : GlobalTheory.Published.CuspRapidDecay → ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (w : D.what₂.Tau → Fin V.rank → ℤ) (v : M.Vec), IsInfFam θ → HolShape M → WtIs M w → IsExtVec M v → ∀ (J : Set (GA D V)) (χ : GA D V → ℂ), ∀ T ∈ Mult θ M J χ, HolForm θ M w J χ (T v) ∧ ZCusp V (T v) := by sorry
