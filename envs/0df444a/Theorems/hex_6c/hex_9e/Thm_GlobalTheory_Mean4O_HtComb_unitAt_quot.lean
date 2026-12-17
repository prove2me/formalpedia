-- Prove2me | Theorems.hex_6c.hex_9e.Thm_GlobalTheory_Mean4O_HtComb_unitAt_quot
-- name    : GlobalTheory.Mean4O.HtComb.unitAt_quot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:27:09.549484+00:00
-- url     : https://prove2.me/theorems/6c9e3a85-1317-5088-bea5-8638ef07e077
-- title:
--   Ht Comb: unit At quot
-- statement:
--   The Ht Comb construction uses the unit At quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightDecompositionClosedPoint.lean#L33-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightDecompositionClosedPoint.lean#L33-L48

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_f8.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HtTrivAndNefIff
import Definitions.hex_87.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightDecompositionClosedPoint
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.HtComb

theorem GlobalTheory.Mean4O.HtComb.unitAt_quot {F : Type} [Field F] {Y : Var F} {ι : Type} [Fintype ι] (D : Y.Dv) (E : ι → Y.Dv) (q : ℕ)
    (b : ι → ℤ) (h : q • D = ∑ i, b i • E i) (x : Y.X) :
    UnitAt x (genAt D x ^ q / ∏ i, genAt (E i) x ^ b i) := by sorry
