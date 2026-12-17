-- Prove2me | Theorems.hex_88.hex_cc.Thm_GlobalTheory_Poinc_Sep_Model_tate_tauIn
-- name    : GlobalTheory.Poinc.Sep.Model.tate_tauIn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:39:11.374411+00:00
-- url     : https://prove2.me/theorems/88ccd437-2404-5f6a-9566-b3a00572a96c
-- title:
--   Model: tate tau In
-- statement:
--   The Model construction uses the tate tau In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsMonomialTauOfTauIn.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsMonomialTauOfTauIn.lean#L32-L34

import Mathlib
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_ef.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMonomialTauOfTauIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Model
variable {V : Type} [CommRing V] [IsDomain V]

theorem GlobalTheory.Poinc.Sep.Model.tate_tauIn (k : ℤ) :
    ∃ τ₀ : Gens (Wit.tate k), TauIn (Wit.tate k) τ₀ ![PowerSeries.X] ![k • mulForm] := by sorry
