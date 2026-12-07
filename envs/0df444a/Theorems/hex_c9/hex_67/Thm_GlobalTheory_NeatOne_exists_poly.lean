-- Prove2me | Theorems.hex_c9.hex_67.Thm_GlobalTheory_NeatOne_exists_poly
-- name    : GlobalTheory.NeatOne.exists_poly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:48:25.94208+00:00
-- url     : https://prove2.me/theorems/c9672c98-9579-5c3c-be5a-da1a4f01251d
-- title:
--   Neat One: exists poly
-- statement:
--   The Neat One construction uses the exists poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubMemSmulTopOfLevel.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubMemSmulTopOfLevel.lean#L10-L29

import Mathlib
import Definitions.hex_e9.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemSmulTopOfNeatLevel
import Definitions.hex_9f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeActionFramedPointsOfUnipotentModTwoPrimes
import Definitions.hex_86.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemSmulTopOfLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.NeatOne

theorem GlobalTheory.NeatOne.exists_poly {g : ℕ} (hg : g.Prime) : ∃ Q : Polynomial ℤ,
    (Polynomial.X + 1 : Polynomial ℤ) ^ g = Polynomial.X ^ g + 1 + (g : Polynomial ℤ) * (Polynomial.X * (1 + Polynomial.X * Q)) := by sorry
