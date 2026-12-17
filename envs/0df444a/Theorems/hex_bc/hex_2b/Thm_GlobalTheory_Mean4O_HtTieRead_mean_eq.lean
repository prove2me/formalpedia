-- Prove2me | Theorems.hex_bc.hex_2b.Thm_GlobalTheory_Mean4O_HtTieRead_mean_eq
-- name    : GlobalTheory.Mean4O.HtTieRead.mean_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:26:54.862136+00:00
-- url     : https://prove2.me/theorems/bc2b231f-4f26-5096-9fe0-189d03f50067
-- title:
--   Ht Tie Read: mean eq
-- statement:
--   The Ht Tie Read construction uses the mean eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedBasePt.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedBasePt.lean#L27-L34

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_7c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMetricFinitelyManyPlacesStatement
import Definitions.hex_07.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootMetricFinitelyManyPlacesStatement
import Definitions.hex_9d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightDecompositionClosedPointStatement
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointBelowAlgebraicStatement
import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightAverageOverLiftsStatement
import Definitions.hex_7b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChangeStatement
import Definitions.hex_ed.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedBasePt
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_69.hex_85.Thm_GlobalTheory_TrueGeo_ExtConj_conj
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TrueGeo_ExtConj_pts
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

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
open GlobalTheory GlobalTheory.Mean4O

theorem GlobalTheory.Mean4O.HtTieRead.mean_eq {D : D7} {O : Setup D} {A : SlopeTestRemainingChoices O.Y} {T : Real0 O.Y} {H : Ht O.Y} (h : O.Reads A T H)
    (y : Pt O.s) (f : (T.M (compPt O.s y)).Fun) (g : ∀ σ, Pts (O.var (compPt O.s y)) σ → ℝ)
    (e : ∀ a i, f a (h.pts.conj (compPt O.s y) y a i) = g _ ((h.man _).pt a (h.pts.conj (compPt O.s y) y a i))) :
    h.pts.mean (compPt O.s y) y f =
      (∑ σ : D.what₂.LL →+* ℂ, ∑ᶠ (w : Pts (O.var (compPt O.s y)) σ) (_ : under w = basePt O.Φ y), g σ w) /
        ((Module.finrank ℚ D.what₂.LL : ℝ) * (Nat.card {z : AlgPt (O.var (compPt O.s y)) // below z.1 = basePt O.Φ y} : ℝ)) := by sorry
