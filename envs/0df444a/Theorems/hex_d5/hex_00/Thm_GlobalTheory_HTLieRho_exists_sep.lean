-- Prove2me | Theorems.hex_d5.hex_00.Thm_GlobalTheory_HTLieRho_exists_sep
-- name    : GlobalTheory.HTLieRho.exists_sep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:38:54.289326+00:00
-- url     : https://prove2.me/theorems/d5000d3e-f40d-5e03-af02-d354e4ac2c7e
-- title:
--   HTLie Rho: exists sep
-- statement:
--   The HTLie Rho construction uses the exists sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorRhoPartLieDeRhamQuotient.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorRhoPartLieDeRhamQuotient.lean#L50-L61

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_0f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionModHodgeFiltration
import Definitions.hex_e5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorRhoPartLieDeRhamQuotient
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.HTLieRho.exists_sep (b : GlobalTheory.UPel.HT.Base D R) (β : R →+* k) {i j : Fin D.a} (hij : i ≠ j) :
    ∃ c : 𝓞 D.F, β (b.t i c) ≠ β (b.t j c) := by sorry
