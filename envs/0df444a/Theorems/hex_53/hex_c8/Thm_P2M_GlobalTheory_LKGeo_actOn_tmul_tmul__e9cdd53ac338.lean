-- Prove2me | Theorems.hex_53.hex_c8.Thm_P2M_GlobalTheory_LKGeo_actOn_tmul_tmul__e9cdd53ac338
-- name    : P2M_GlobalTheory_LKGeo_actOn_tmul_tmul__e9cdd53ac338
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:48:31.178774+00:00
-- url     : https://prove2.me/theorems/53c8fd65-dec0-5f9d-a256-dc5c047b4db8
-- title:
--   P2 M Global Theory LKGeo act On tmul tmul  e9cdd53ac338: P2 M Global Theory LKGeo act On tmul tmul  e9cdd53ac338
-- statement:
--   The P2 M Global Theory LKGeo act On tmul tmul  e9cdd53ac338 construction uses the P2 M Global Theory LKGeo act On tmul tmul  e9cdd53ac338 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitSectionDivisorEq.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitSectionDivisorEq.lean#L14-L20

import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Definitions.hex_d7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitSectionDivisorEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
open scoped TensorProduct
set_option autoImplicit false
open GlobalTheory GlobalTheory.LKGeo

theorem P2M_GlobalTheory_LKGeo_actOn_tmul_tmul__e9cdd53ac338 {C V : Type} [Ring C] [Algebra ℚ C] [AddCommGroup V] [Module ℚ V]
    (rep : C →ₐ[ℚ] Module.End ℚ V) (R : Type) [CommRing R] [Algebra ℚ R] (r a : R) (c : C) (v : V) :
    actOn rep R (r ⊗ₜ c) (a ⊗ₜ v) = (r * a) ⊗ₜ rep c v := by sorry

alias «GlobalTheory».«LKGeo».«actOn_tmul_tmul'» := P2M_GlobalTheory_LKGeo_actOn_tmul_tmul__e9cdd53ac338
