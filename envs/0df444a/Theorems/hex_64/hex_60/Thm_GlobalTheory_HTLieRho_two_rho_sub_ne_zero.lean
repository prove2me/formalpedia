-- Prove2me | Theorems.hex_64.hex_60.Thm_GlobalTheory_HTLieRho_two_rho_sub_ne_zero
-- name    : GlobalTheory.HTLieRho.two_rho_sub_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:09:10.618481+00:00
-- url     : https://prove2.me/theorems/64605b1a-a41c-540a-8a73-f490f11566c2
-- title:
--   HTLie Rho: two rho sub ne zero
-- statement:
--   The HTLie Rho construction uses the two rho sub ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorRhoPartLieDeRhamQuotient.lean#L22-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorRhoPartLieDeRhamQuotient.lean#L22-L42

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_0f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionModHodgeFiltration
import Definitions.hex_e5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorRhoPartLieDeRhamQuotient
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTLieRho
open GlobalTheory.Serre
variable {p : ℕ} [Fact p.Prime] {D : GlobalTheory.UPel.HT.Datum p} {R : Type} [CommRing R]
  {N : ℕ} {k : Type} [Field k] {t : Sp k ⟶ Sp R}

theorem GlobalTheory.HTLieRho.two_rho_sub_ne_zero (b : GlobalTheory.UPel.HT.Base D R) (β : R →+* k) :
    β b.ρ - ((D.tr : k) - β b.ρ) ≠ 0 := by sorry
