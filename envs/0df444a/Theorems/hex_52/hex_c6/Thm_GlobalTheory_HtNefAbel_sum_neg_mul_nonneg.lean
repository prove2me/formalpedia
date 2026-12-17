-- Prove2me | Theorems.hex_52.hex_c6.Thm_GlobalTheory_HtNefAbel_sum_neg_mul_nonneg
-- name    : GlobalTheory.HtNefAbel.sum_neg_mul_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:35:03.42314+00:00
-- url     : https://prove2.me/theorems/52c690d9-439d-5dc9-b206-7d190785ba9f
-- title:
--   Ht Nef Abel: sum neg mul nonneg
-- statement:
--   The Ht Nef Abel construction uses the sum neg mul nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefCombinationOfPartialIndicators.lean#L35-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefCombinationOfPartialIndicators.lean#L35-L61

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_4a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHeightTensorAdditiveOnCurves
import Definitions.hex_da.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefCombinationOfPartialIndicators
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
open GlobalTheory GlobalTheory.HtNefAbel

theorem GlobalTheory.HtNefAbel.sum_neg_mul_nonneg (T : Type) [Fintype T] (N : ℕ) (g : T × Fin N → ℤ)
    (h₁ : ∀ τ : T, ∀ i : ℕ, i < N → 0 ≤ ∑ x : T × Fin N, (if x.1 = τ ∧ x.2.val < i then -1 else 0 : ℤ) * g x)
    (h₂ : ∀ τ : T, 0 ≤ ∑ x : T × Fin N, (if x.1 = τ then 1 else 0 : ℤ) * g x)
    (h₃ : ∀ τ : T, 0 ≤ ∑ x : T × Fin N, (if x.1 = τ then -1 else 0 : ℤ) * g x)
    (n : T → Fin N → ℤ) (hn : ∀ τ, Antitone (n τ)) : 0 ≤ ∑ x : T × Fin N, -n x.1 x.2 * g x := by sorry
