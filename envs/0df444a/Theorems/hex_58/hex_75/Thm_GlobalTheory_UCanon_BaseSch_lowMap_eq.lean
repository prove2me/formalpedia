-- Prove2me | Theorems.hex_58.hex_75.Thm_GlobalTheory_UCanon_BaseSch_lowMap_eq
-- name    : GlobalTheory.UCanon.BaseSch.lowMap_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:52:09.822924+00:00
-- url     : https://prove2.me/theorems/5875e0db-cadd-57e5-9d70-9e7b3dfecd59
-- title:
--   Base Sch: low Map eq
-- statement:
--   The Base Sch construction uses the low Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseSchOfHomScheme.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseSchOfHomScheme.lean#L27-L30

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_f7.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShimuraObjectPullbackCompCancel
import Definitions.hex_fd.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypePreimageFromSpecStalk
import Definitions.hex_b0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseSchOfHomScheme
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UCanon GlobalTheory.UCanon.BaseSch
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.UCanon.BaseSch.lowMap_eq {l : Geo.Tor.Level H} (c : Coeff l) {A : Type} [CommRing A] (b : c.F →+* A) :
    lowMap c b = spMap b ≫ lowMap c (RingHom.id c.F) := by sorry
