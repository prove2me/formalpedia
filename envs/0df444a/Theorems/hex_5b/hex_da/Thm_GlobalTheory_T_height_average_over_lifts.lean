-- Prove2me | Theorems.hex_5b.hex_da.Thm_GlobalTheory_T_height_average_over_lifts
-- name    : GlobalTheory.T.height_average_over_lifts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:54:21.801722+00:00
-- url     : https://prove2.me/theorems/5bda3d93-15a4-5150-8e04-8c8ea2ba34e0
-- title:
--   T: height average over lifts
-- statement:
--   The T construction uses the height average over lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightAverageOverLiftsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightAverageOverLiftsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_4a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightAverageOverLifts
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightAverageOverLiftsStatement
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.height_average_over_lifts : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (e : ℕ) (M : Man e) (I : ManIs M Y) (x : Y.X) (d : ℕ) (z : ∀ a, Fin (d + 1) → M.X a) (g : ∀ σ, Pts Y σ → ℝ), IsClosed ({x} : Set Y.X) → I.Lists x z → M.κ * ∑ a, (∑ i, g (I.ε a) (I.pt a (z a i))) / ((d : ℝ) + 1) = (∑ σ : F →+* ℂ, ∑ᶠ (w : Pts Y σ) (_ : under w = x), g σ w) / ((Module.finrank ℚ F : ℝ) * (Nat.card {y : AlgPt Y // below y.1 = x} : ℝ)) := by sorry
