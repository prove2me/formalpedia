-- Prove2me | Theorems.hex_79.hex_00.Thm_GlobalTheory_UPel_HT_relMap_spec
-- name    : GlobalTheory.UPel.HT.relMap_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:03:58.666556+00:00
-- url     : https://prove2.me/theorems/7900efa9-5b8d-50c0-8489-bbfcb2c061b4
-- title:
--   HT: rel Map spec
-- statement:
--   The HT construction uses the rel Map spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowEqPowOfModEqSim.lean#L289-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowEqPowOfModEqSim.lean#L289-L292

import Mathlib
import Definitions.hex_94.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompPowPts
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectMapsComposeCancel
import Definitions.hex_69.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyIso
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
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

theorem GlobalTheory.UPel.HT.relMap_spec {b : Base D R} (hK : 0 < K) (hKp : K.Coprime p) (F : RepFam b K) (a : levelGrp D N K) :
    relMap hK hKp F a ≫ F.s = F.s ∧
      Nonempty (ObjMap (F.univ.resim hK hKp (levelGrp.sys a)) F.univ (relMap hK hKp F a)) := by sorry
