-- Prove2me | Theorems.hex_d8.hex_7c.Thm_GlobalTheory_DrinLev_HT_MulModel_isHeckeWit_mul
-- name    : GlobalTheory.DrinLev.HT.MulModel.isHeckeWit_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T07:28:10.122597+00:00
-- url     : https://prove2.me/theorems/d87c1cce-4e58-5a77-b2ba-e68452c09de9
-- title:
--   Mul Model: is Hecke Wit mul
-- statement:
--   The Mul Model construction uses the is Hecke Wit mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsMonHomIdPow.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsMonHomIdPow.lean#L68-L70

import Mathlib
import Definitions.hex_1c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsHeckeMapLevRefl
import Definitions.hex_81.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForgetIsHeckeOne
import Definitions.hex_b7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPosOfCoprime
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMonHomIdPow
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory GlobalTheory.AV GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo
open GlobalTheory GlobalTheory.DrinLev GlobalTheory.DrinLev.HT GlobalTheory.DrinLev.HT.MulModel
open GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R}
variable {G : HTGroup p} (L : Link D G)

theorem GlobalTheory.DrinLev.HT.MulModel.isHeckeWit_mul {N : ℕ} (M : Model b N) (c : ℕ) (hc : c.Coprime p) :
    IsHeckeWit L 1 M M (𝟙 M.X) M.univ (𝟙 _ ^ c) (𝟙 _ ^ c) c (c * c) (GlobalTheory.UPel.HT.EtLev.LevForget.idMap M.univ) := by sorry
