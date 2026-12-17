-- Prove2me | Theorems.hex_bc.hex_fc.Thm_GlobalTheory_FinDiffPow_sum_multiDiff_eq_zero
-- name    : GlobalTheory.FinDiffPow.sum_multiDiff_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:20:45.315411+00:00
-- url     : https://prove2.me/theorems/bcfcfb13-9f23-5bde-8ef5-ef683da838dc
-- title:
--   Fin Diff Pow: sum multi Diff eq zero
-- statement:
--   The Fin Diff Pow construction uses the sum multi Diff eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiDifferenceVanishesOfInvariance.lean#L12-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiDifferenceVanishesOfInvariance.lean#L12-L72

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_8a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiDifferenceVanishesOfInvariance
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open scoped Classical
open GlobalTheory GlobalTheory.FinDiffPow

theorem GlobalTheory.FinDiffPow.sum_multiDiff_eq_zero : ∀ (A : Type 1) [AddCommGroup A] (f : A → ℤ) (d : ℕ), DiffVanish (d + 1) f → ∀ (N : ℕ) (g : Fin N → A) (p : ℕ), 2 ≤ p → (∀ (a : ℕ) (c : A), ∑ i, f (p ^ a • g i + c) = (N : ℤ) * f c) → ∀ (m D : ℕ) (S : Finset (Fin D)), S.Nonempty → ∀ P : Fin D → A, ∑ i, multiDiff (fun j => if j ∈ S then m • g i else P j) f 0 = 0 := by sorry
