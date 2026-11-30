-- Prove2me | Theorems.hex_8e.hex_8e.Thm_GlobalTheory_AlphaPair_AlphaPt_pairsTriv_iff_cubWeil
-- name    : GlobalTheory.AlphaPair.AlphaPt.pairsTriv_iff_cubWeil
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:17:29.527163+00:00
-- url     : https://prove2.me/theorems/8e8ebb5d-b4d1-5106-b7c8-9782b26ce4ba
-- title:
--   Alpha Pt: pairs Triv iff cub Weil
-- statement:
--   The Alpha Pt construction uses the pairs Triv iff cub Weil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/CubWeilOneIffPairOne.lean#L103-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/CubWeilOneIffPairOne.lean#L103-L108

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_56.hex_44.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_MulSelfEqOneOfWeilIsInv
import Definitions.hex_63.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_SemiAbelianAxisTangent
import Definitions.hex_2f.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Jets_CubWeilOneIffPairOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlphaPair
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
variable {k : Type} [Field k] {κ : Sp k ⟶ S} {l : ℕ}

theorem GlobalTheory.AlphaPair.AlphaPt.pairsTriv_iff_cubWeil [CharP k l] {L : RigLB G} (c : CubicalStr G L) (α : AlphaPt G κ l) (hl : l ≠ 0) :
    α.PairsTriv c ↔ ∀ (B : Type) [CommRing B] [Algebra k B] [Module.Finite k B] (aug : B →ₐ[k] k),
      (∀ b, aug b = 0 → IsNilpotent b) → ∀ (s : B) (_ : s ^ 2 = 0) (h : s ^ l = 0) (y : overAt κ B ⟶ G),
        Formalism.L2.Pj.homAt κ aug ≫ y = 1 → y ^ l = 1 → GlobalTheory.UU.CubWeil c l (α.pt B s h) y 1 := by sorry
