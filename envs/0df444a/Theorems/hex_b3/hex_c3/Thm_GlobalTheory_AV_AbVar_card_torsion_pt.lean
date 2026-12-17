-- Prove2me | Theorems.hex_b3.hex_c3.Thm_GlobalTheory_AV_AbVar_card_torsion_pt
-- name    : GlobalTheory.AV.AbVar.card_torsion_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:52:55.459542+00:00
-- url     : https://prove2.me/theorems/b3c34c36-a8b0-52d7-85e7-e7a681fa8f91
-- title:
--   Ab Var: card torsion pt
-- statement:
--   The Ab Var construction uses the card torsion pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardTorsionGeometricPointsEqPowTwoDim.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardTorsionGeometricPointsEqPowTwoDim.lean#L19-L32

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_60.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyDegreeEqCardKernelOfKilledByInvertibleStatement
import Definitions.hex_70.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIntCastSmulIsogenyDegreeStatement
import Definitions.hex_97.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionGeometricPointsEqPowTwoDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar

theorem GlobalTheory.AV.AbVar.card_torsion_pt (K : Type) [Field K] (A : AbVar K) (n : ℕ) (hn : (n : K) ≠ 0) :
    Nat.card {x : A.Pt // x ^ n = 1} = n ^ (2 * A.dim) := by sorry
