-- Prove2me | Theorems.hex_4d.hex_ea.Thm_P2M_GlobalTheory_T_polAV_descends_to_countable_subfield__1b8dce998888
-- name    : P2M_GlobalTheory_T_polAV_descends_to_countable_subfield__1b8dce998888
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:44.96503+00:00
-- url     : https://prove2.me/theorems/4deacabd-fddc-59f2-b4f5-d26c1d5ff2c1
-- title:
--   P2 M Global Theory T pol AV descends to countable subfield  1b8dce998888: P2 M Global Theory T pol AV descends to countable subfield  1b8dce998888
-- statement:
--   The P2 M Global Theory T pol AV descends to countable subfield  1b8dce998888 construction uses the P2 M Global Theory T pol AV descends to countable subfield  1b8dce998888 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PolAVDescendsToCountableSubfieldStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PolAVDescendsToCountableSubfieldStatement.lean#L11-L12

import Mathlib
import Definitions.hex_e7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolAVDescendsToCountableSubfield
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsQkPullEquiv
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_35.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolAVDescendsToCountableSubfieldStatement
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_polAV_descends_to_countable_subfield__1b8dce998888 : ∀ (K : Type) [Field K] (P : PolAV (Sp K)) (J I : Type) [Finite J] [Finite I] (a : J → (P.A ⟶ P.A)) (x : I → (𝟙_ (Over (Sp K)) ⟶ P.A)), ∃ (K₀ : Subfield K) (P₀ : PolAV (Sp K₀)) (Φ : P.A.left ⟶ P₀.A.left) (a₀ : J → (P₀.A ⟶ P₀.A)) (x₀ : I → (𝟙_ (Over (Sp K₀)) ⟶ P₀.A)), Countable K₀ ∧ IsGrpPullback P.A P₀.A (spMap K₀.subtype) Φ ∧ LBIso P.L (P₀.L.pull Φ) ∧ (∀ j, (a j).left ≫ Φ = Φ ≫ (a₀ j).left) ∧ ∀ i, (x i).left ≫ Φ = spMap K₀.subtype ≫ (x₀ i).left := by sorry

alias «GlobalTheory».«T».«polAV_descends_to_countable_subfield'» := P2M_GlobalTheory_T_polAV_descends_to_countable_subfield__1b8dce998888
