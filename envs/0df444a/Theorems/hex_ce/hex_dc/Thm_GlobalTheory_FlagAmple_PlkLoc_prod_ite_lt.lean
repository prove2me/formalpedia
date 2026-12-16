-- Prove2me | Theorems.hex_ce.hex_dc.Thm_GlobalTheory_FlagAmple_PlkLoc_prod_ite_lt
-- name    : GlobalTheory.FlagAmple.PlkLoc.prod_ite_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:48:23.297331+00:00
-- url     : https://prove2.me/theorems/cedc7d82-68fd-5992-8ce1-52336b3922c7
-- title:
--   Plk Loc: prod ite lt
-- statement:
--   The Plk Loc construction uses the prod ite lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerFunctionRegularAtPoint.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerFunctionRegularAtPoint.lean#L17-L31

import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerFunctionRegularAtPoint
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagAmple GlobalTheory.FlagAmple.PlkLoc
open GlobalTheory.Cartier.CartierDiv

theorem GlobalTheory.FlagAmple.PlkLoc.prod_ite_lt {M : Type} [CommMonoid M] {n : ℕ} (i : Fin n) (f : Fin n → M) :
    (∏ a : Fin n, if (a : ℕ) < (i : ℕ) then f a else 1) =
      ∏ a : Fin (i : ℕ), f (Fin.castLE i.2.le a) := by sorry
