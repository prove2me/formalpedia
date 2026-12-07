-- Prove2me | Theorems.hex_8d.hex_45.Thm_P2M_GlobalTheory_RootOfUniformiserDVR_val_term_le_one__008d6a39ac3b
-- name    : P2M_GlobalTheory_RootOfUniformiserDVR_val_term_le_one__008d6a39ac3b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:34:03.602543+00:00
-- url     : https://prove2.me/theorems/8d452140-378e-5b0f-af52-2b646f1b5ff9
-- title:
--   P2 M Global Theory Root Of Uniformiser DVR val term le one  008d6a39ac3b: P2 M Global Theory Root Of Uniformiser DVR val term le one  008d6a39ac3b
-- statement:
--   The P2 M Global Theory Root Of Uniformiser DVR val term le one  008d6a39ac3b construction uses the P2 M Global Theory Root Of Uniformiser DVR val term le one  008d6a39ac3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AutomorphismCongrOneOnAdjoinRootUniformiser.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AutomorphismCongrOneOnAdjoinRootUniformiser.lean#L15-L29

import Mathlib
import Definitions.hex_ee.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyTorusExtensionOfIsAlgClosed
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_d9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AutomorphismCongrOneOnAdjoinRootUniformiser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open Polynomial
open GlobalTheory GlobalTheory.RootOfUniformiserDVR

theorem P2M_GlobalTheory_RootOfUniformiserDVR_val_term_le_one__008d6a39ac3b {F : Type} [Field F] {O : ValuationSubring F} {β : Type} (s : Finset β) (f : β → F)
    (hf : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → O.valuation (f i) = O.valuation (f j) → i = j)
    (hs : O.valuation (∑ i ∈ s, f i) ≤ 1) : ∀ i ∈ s, O.valuation (f i) ≤ 1 := by sorry

alias «GlobalTheory».«RootOfUniformiserDVR».«val_term_le_one'» := P2M_GlobalTheory_RootOfUniformiserDVR_val_term_le_one__008d6a39ac3b
