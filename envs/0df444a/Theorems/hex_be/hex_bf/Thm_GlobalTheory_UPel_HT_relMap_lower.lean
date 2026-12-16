-- Prove2me | Theorems.hex_be.hex_bf.Thm_GlobalTheory_UPel_HT_relMap_lower
-- name    : GlobalTheory.UPel.HT.relMap_lower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:37:24.190289+00:00
-- url     : https://prove2.me/theorems/bebf6034-8ca0-5b24-8adf-12a564197149
-- title:
--   HT: rel Map lower
-- statement:
--   The HT construction uses the rel Map lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowEqPowOfModEqSim.lean#L313-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowEqPowOfModEqSim.lean#L313-L324

import Mathlib
import Definitions.hex_94.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompPowPts
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectMapsComposeCancel
import Definitions.hex_69.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyIso
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Theorems.hex_ac.hex_15.Thm_Formalism_MainNotions_WeightAlgebra_ScalB_lower
import Theorems.hex_0d.hex_86.Thm_GlobalTheory_DegreeGrowth_lower
import Theorems.hex_27.hex_44.Thm_GlobalTheory_LiftsToDetOne_lower
import Theorems.hex_73.hex_48.Thm_GlobalTheory_LiftsToSymplectic_lower
import Theorems.hex_b1.hex_a8.Thm_GlobalTheory_VolFin_lower
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {p : ℕ} [Fact p.Prime]
variable {D : Datum p} {N K : ℕ}
variable {R : Type} [CommRing R]

theorem GlobalTheory.UPel.HT.relMap_lower {b : Base D R} {M₁ : ℕ} (hN : 0 < N) (hM : 0 < M₁) (hc : (N * M₁).Coprime p)
    (F : RepFam b (N * M₁)) (a : levelGrp D N (N * M₁)) :
    Nonempty (ObjMap (F.univ.lower hN hM hc) (F.univ.lower hN hM hc) (relMap (Nat.mul_pos hN hM) hc F a)) := by sorry
