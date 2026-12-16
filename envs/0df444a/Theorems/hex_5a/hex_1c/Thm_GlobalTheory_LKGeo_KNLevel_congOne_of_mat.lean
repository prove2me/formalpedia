-- Prove2me | Theorems.hex_5a.hex_1c.Thm_GlobalTheory_LKGeo_KNLevel_congOne_of_mat
-- name    : GlobalTheory.LKGeo.KNLevel.congOne_of_mat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:18:55.295558+00:00
-- url     : https://prove2.me/theorems/5a1cc620-fe2b-5599-bf05-7c2bfc8695cd
-- title:
--   KNLevel: cong One of mat
-- statement:
--   The KNLevel construction uses the cong One of mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelEqKN.lean#L94-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelEqKN.lean#L94-L115

import Mathlib
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Classify
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Definitions.hex_76.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelEqKN
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open scoped TensorProduct
open scoped Classical
open scoped RestrictedProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKGeo GlobalTheory.LKGeo.KNLevel
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {κ : Type} [Fintype κ] [DecidableEq κ] {G : HTGroup p}

theorem GlobalTheory.LKGeo.KNLevel.congOne_of_mat (b : Module.Basis κ ℤ D.La) (L : Link D G) {N : ℕ} (hN : 0 < N) {g : G.GAf}
    (h : ∀ i j, IsIntAf (((N : ℚ)⁻¹ • (matL b L (((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).1 : (AfP p ⊗[ℚ] G.C)ˣ) :
      AfP p ⊗[ℚ] G.C) - 1)) i j)) : L.CongOne N g := by sorry
