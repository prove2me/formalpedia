-- Prove2me | Theorems.hex_cf.hex_5b.Thm_GlobalTheory_UPel_HT_relMap_eq
-- name    : GlobalTheory.UPel.HT.relMap_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:53:00.538399+00:00
-- url     : https://prove2.me/theorems/cf5b3835-040e-55db-9600-c605f4823e9d
-- title:
--   HT: rel Map eq
-- statement:
--   The HT construction uses the rel Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowEqPowOfModEqSim.lean#L294-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowEqPowOfModEqSim.lean#L294-L298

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

theorem GlobalTheory.UPel.HT.relMap_eq {b : Base D R} (hK : 0 < K) (hKp : K.Coprime p) (F : RepFam b K) (a : levelGrp D N K)
    (t : SimSys D N K) (ht : t.Lifts a) (f : F.X ⟶ F.X) (hf : f ≫ F.s = F.s)
    (m : ObjMap (F.univ.resim hK hKp t) F.univ f) : f = relMap hK hKp F a := by sorry
