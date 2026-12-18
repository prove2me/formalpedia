-- Prove2me | Theorems.hex_b6.hex_ee.Thm_P2M_GlobalTheory_GroupBplus_Aff_torsMap_inv__133beeabf3d7
-- name    : P2M_GlobalTheory_GroupBplus_Aff_torsMap_inv__133beeabf3d7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:36:03.726953+00:00
-- url     : https://prove2.me/theorems/b6ee2a4d-942f-57c4-b7b5-951411de6667
-- title:
--   P2 M Global Theory Group Bplus Aff tors Map inv  133beeabf3d7: P2 M Global Theory Group Bplus Aff tors Map inv  133beeabf3d7
-- statement:
--   The P2 M Global Theory Group Bplus Aff tors Map inv  133beeabf3d7 construction uses the P2 M Global Theory Group Bplus Aff tors Map inv  133beeabf3d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionOrderComultiplication.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionOrderComultiplication.lean#L25-L27

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_38.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPrechartStatement
import Definitions.hex_d3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartGroupStatement
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparateStatement
import Definitions.hex_b5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTorsionPrechartCoverStatement
import Definitions.hex_d7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechartTranslateOrderStatement
import Definitions.hex_8b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionOrderComultiplication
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {N : ℕ}

theorem P2M_GlobalTheory_GroupBplus_Aff_torsMap_inv__133beeabf3d7 {B C : Type} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (z : Tors G N B) : torsMap φ z⁻¹ = (torsMap φ z)⁻¹ := by sorry

alias «GlobalTheory».«GroupBplus».«Aff».«torsMap_inv'» := P2M_GlobalTheory_GroupBplus_Aff_torsMap_inv__133beeabf3d7
