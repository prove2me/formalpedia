-- Prove2me | Theorems.hex_54.hex_79.Thm_GlobalTheory_ShFam_ParamTwo_numL_congr_supported
-- name    : GlobalTheory.ShFam.ParamTwo.numL_congr_supported
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:06:28.308529+00:00
-- url     : https://prove2.me/theorems/54795cb1-19db-5c87-9080-dec14f2ef4a1
-- title:
--   Param Two: num L congr supported
-- statement:
--   The Param Two construction uses the num L congr supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticMixedVolumeParameterMaxTwo.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticMixedVolumeParameterMaxTwo.lean#L28-L42

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_2a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeParameterMaxTwo
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.BasicNotions.DV
open MvPolynomial Formalism.BasicNotions.DV
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.ParamTwo
open GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo

theorem GlobalTheory.ShFam.ParamTwo.numL_congr_supported {A : Type} (num num' : Multiset A → ℝ) (d : ℕ) (s : Set A)
    (h : ∀ M : Multiset A, (∀ a ∈ M, a ∈ s) → num M = num' M) (P : MvPolynomial A ℝ)
    (hP : P ∈ MvPolynomial.supported ℝ s) : numL num d P = numL num' d P := by sorry
