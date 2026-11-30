-- Prove2me | Theorems.hex_89.hex_56.Thm_Formalism_MainNotions_ArithmeticCylinders_place_law_of_statement
-- name    : Formalism.MainNotions.ArithmeticCylinders.place_law_of_statement
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T14:01:12.918317+00:00
-- url     : https://prove2.me/theorems/89564973-e388-5203-8566-1c0bddaa64c6
-- title:
--   Arithmetic Cylinders: place law of statement
-- statement:
--   The Arithmetic Cylinders construction uses the place law of statement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArithmeticCylinders.lean#L375-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArithmeticCylinders.lean#L375-L386

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders
open Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial Filter Topology
open scoped ComplexOrder
variable (D : D7)
variable {D}
variable (D)
variable {D}

theorem Formalism.MainNotions.ArithmeticCylinders.place_law_of_statement (A : AllRows D) (hL : ConclusionL D) (hg : ∀ k, 2 * D.R.r ≤ D.host.g k)
    (hV : ∀ k v, ∃ ψ₀ : AddChar (ZMod (D.host.g k)) ℂ, ψ₀ ≠ 1 ∧
      (A.eVec k v = eUk D k ψ₀ ∨ A.eVec k v = eJk D k ψ₀)) :
    PlaceLawIdempotents A 6 := by sorry
