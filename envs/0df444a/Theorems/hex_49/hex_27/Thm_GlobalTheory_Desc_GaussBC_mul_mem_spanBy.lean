-- Prove2me | Theorems.hex_49.hex_27.Thm_GlobalTheory_Desc_GaussBC_mul_mem_spanBy
-- name    : GlobalTheory.Desc.GaussBC.mul_mem_spanBy
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:10:49.252277+00:00
-- url     : https://prove2.me/theorems/49271e47-6459-5f94-96a4-236477256deb
-- title:
--   Gauss BC: mul mem span By
-- statement:
--   The Gauss BC construction uses the mul mem span By property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussPropertySemiAbelianFlatBaseChangeDvr.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussPropertySemiAbelianFlatBaseChangeDvr.lean#L56-L58

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_ae.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeSendsClosedFibreGenericPointDvrStatement
import Definitions.hex_aa.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularAtPointFunctionFieldMapOfGenericPointCompStatement
import Definitions.hex_2a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDvrClosedFibreStalkUniformiserStatement
import Definitions.hex_c9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSpanVanishingEqUniformiserMulStatement
import Definitions.hex_07.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearlyDisjointFunctionFieldOfFlatBaseChangeStatement
import Definitions.hex_37.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussPropertySemiAbelianFlatBaseChangeDvr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.GaussBC
variable {R₁ F₁ : Type} [CommRing R₁] [CommRing F₁] (c : R₁ →+* F₁)

theorem GlobalTheory.Desc.GaussBC.mul_mem_spanBy {T : Set F₁} {v : F₁} (hv : v ∈ spanBy c T) (d : R₁) : c d * v ∈ spanBy c T := by sorry
