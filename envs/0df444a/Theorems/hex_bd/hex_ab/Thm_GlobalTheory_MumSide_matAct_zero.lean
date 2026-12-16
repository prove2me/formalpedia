-- Prove2me | Theorems.hex_bd.hex_ab.Thm_GlobalTheory_MumSide_matAct_zero
-- name    : GlobalTheory.MumSide.matAct_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:02:26.760482+00:00
-- url     : https://prove2.me/theorems/bdab9218-5cf5-51c2-a5d5-e81ba877876a
-- title:
--   Mum Side: mat Act zero
-- statement:
--   The Mum Side construction uses the mat Act zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinProdIsGen.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinProdIsGen.lean#L66-L69

import Mathlib
import Definitions.hex_a2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomOfMulComp
import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_91.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinProdIsGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.MumSide
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}

theorem GlobalTheory.MumSide.matAct_zero (T : Tens D D' W) : GlobalTheory.TensAct.matAct T 0 = 1 := by sorry
