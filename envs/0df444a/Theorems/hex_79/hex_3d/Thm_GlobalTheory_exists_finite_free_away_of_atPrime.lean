-- Prove2me | Theorems.hex_79.hex_3d.Thm_GlobalTheory_exists_finite_free_away_of_atPrime
-- name    : GlobalTheory.exists_finite_free_away_of_atPrime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:31:45.820158+00:00
-- url     : https://prove2.me/theorems/793d2cbe-acb6-598d-9791-b14dc4270e38
-- title:
--   Global Theory: exists finite free away of at Prime
-- statement:
--   The Global Theory construction uses the exists finite free away of at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFreeSpreadsOutFromLocalization.lean#L11-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFreeSpreadsOutFromLocalization.lean#L11-L55

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ad.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSpreadsOutFromLocalizationAtPrimeStatement
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeSpreadsOutFromLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory

theorem GlobalTheory.exists_finite_free_away_of_atPrime (R : Type) [CommRing R] (q : PrimeSpectrum R) (B : Type) [CommRing B]
    [Algebra R B] [Algebra.FinitePresentation R B]
    (hfin : Module.Finite (Localization.AtPrime q.asIdeal) ((Localization.AtPrime q.asIdeal) ⊗[R] B))
    (hfree : Module.Free (Localization.AtPrime q.asIdeal) ((Localization.AtPrime q.asIdeal) ⊗[R] B)) :
    ∃ r : R, r ∉ q.asIdeal ∧ Module.Finite (Localization.Away r) (Localization.Away r ⊗[R] B) ∧
      Module.Free (Localization.Away r) (Localization.Away r ⊗[R] B) := by sorry
