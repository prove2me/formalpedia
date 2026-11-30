-- Prove2me | Theorems.hex_7b.hex_cf.Thm_P2M_GlobalTheory_ZH_FreeNear_isPrimitiveRoot__N_ac877d5e288b
-- name    : P2M_GlobalTheory_ZH_FreeNear_isPrimitiveRoot__N_ac877d5e288b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:26.925063+00:00
-- url     : https://prove2.me/theorems/7bcfc43e-6caa-5d6e-9207-67fa077519fa
-- title:
--   P2 M Global Theory ZH Free Near is Primitive Root  N ac877d5e288b: P2 M Global Theory ZH Free Near is Primitive Root  N ac877d5e288b
-- statement:
--   The P2 M Global Theory ZH Free Near is Primitive Root  N ac877d5e288b construction uses the P2 M Global Theory ZH Free Near is Primitive Root  N ac877d5e288b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsBasisLatticeNear.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsBasisLatticeNear.lean#L79-L80

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisAdaptedToIdempotents
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FreeNear
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)

theorem P2M_GlobalTheory_ZH_FreeNear_isPrimitiveRoot__N_ac877d5e288b : IsPrimitiveRoot S.ζN S.N := by sorry

alias «GlobalTheory».«ZH».«FreeNear».«isPrimitiveRoot_ζN» := P2M_GlobalTheory_ZH_FreeNear_isPrimitiveRoot__N_ac877d5e288b
