-- Prove2me | Theorems.hex_bd.hex_51.Thm_P2M_GlobalTheory_LevelCarry_unitOn_inj__6ea5aa013be0
-- name    : P2M_GlobalTheory_LevelCarry_unitOn_inj__6ea5aa013be0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T19:41:54.137277+00:00
-- url     : https://prove2.me/theorems/bd51cdec-7f80-5ee4-98b8-a86711559761
-- title:
--   P2 M Global Theory Level Carry unit On inj  6ea5aa013be0: P2 M Global Theory Level Carry unit On inj  6ea5aa013be0
-- statement:
--   The P2 M Global Theory Level Carry unit On inj  6ea5aa013be0 construction uses the P2 M Global Theory Level Carry unit On inj  6ea5aa013be0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelStructureBaseChangeLabelsTorsion.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelStructureBaseChangeLabelsTorsion.lean#L21-L26

import Mathlib
import Definitions.hex_df.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TanRel
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_25.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureBaseChangeLabelsTorsion
import Theorems.hex_61.hex_09.Thm_P2M_GlobalTheory_PrimUnif_unitOn_inj__d34e40355634

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LevelCarry

theorem P2M_GlobalTheory_LevelCarry_unitOn_inj__6ea5aa013be0 {R : Type} [CommRing R] : Function.Injective (unitOn (R := R)) := by sorry

alias «GlobalTheory».«LevelCarry».«unitOn_inj'» := P2M_GlobalTheory_LevelCarry_unitOn_inj__6ea5aa013be0
