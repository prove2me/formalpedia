-- Prove2me | Theorems.hex_c4.hex_3c.Thm_GlobalTheory_T_heckeChar_trivialAtPlace_of_degOne_cofinite_trivial
-- name    : GlobalTheory.T.heckeChar_trivialAtPlace_of_degOne_cofinite_trivial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:38:13.197718+00:00
-- url     : https://prove2.me/theorems/c43c5fd7-ca83-57be-8f70-cc3016d8eb3f
-- title:
--   T: hecke Char trivial At Place of deg One cofinite trivial
-- statement:
--   The T construction uses the hecke Char trivial At Place of deg One cofinite trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharTrivialAtPlaceOfDegOneCofiniteTrivialStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharTrivialAtPlaceOfDegOneCofiniteTrivialStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ec.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharTrivialAtPlaceOfDegOneCofiniteTrivial
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_3d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharTrivialAtPlaceOfDegOneCofiniteTrivialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain HeckeValGen GlobalTheory.HeckeSplit
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeChar_trivialAtPlace_of_degOne_cofinite_trivial : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] [Algebra.IsQuadraticExtension F E] (χ : Ideles E →* ℂˣ), IsHeckeChar E χ → (∀ᶠ w in Filter.cofinite, DegOne F w → TrivAt χ w) → (∀ x : (InfiniteAdeleRing E)ˣ, χ (infIdele E x) = 1) → ∀ w, TrivAt χ w := by sorry
