-- Prove2me | Theorems.hex_5b.hex_6e.Thm_GlobalTheory_Mean4O_isIntegral_toAlgNumbers
-- name    : GlobalTheory.Mean4O.isIntegral_toAlgNumbers
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:44:45.78349+00:00
-- url     : https://prove2.me/theorems/5b6e6c8e-5f1d-5580-adfd-6e68dae62c6d
-- title:
--   Mean4 O: is Integral to Alg Numbers
-- statement:
--   The Mean4 O construction uses the is Integral to Alg Numbers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedPointBelowAlgebraic.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedPointBelowAlgebraic.lean#L14-L24

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_99.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointBelowAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O

theorem GlobalTheory.Mean4O.isIntegral_toAlgNumbers {F : Type} [Field F] [CharZero F]
    (φ : F →+* (algebraicClosure ℚ ℂ)) : φ.IsIntegral := by sorry
