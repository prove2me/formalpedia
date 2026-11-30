-- Prove2me | Theorems.hex_c5.hex_da.Thm_GlobalTheory_T_residue_field_generated_spec
-- name    : GlobalTheory.T.residue_field_generated_spec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:34:20.941824+00:00
-- url     : https://prove2.me/theorems/c5dada4b-9b4e-43a2-900a-43b90dd331ba
-- title:
--   T: residue field generated spec
-- statement:
--   The T construction uses the residue field generated spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueFieldGeneratedSpecStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueFieldGeneratedSpecStatement.lean#L8-L10

import Mathlib
import Definitions.hex_e8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldGeneratedSpec
import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_3c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldGeneratedSpecStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.residue_field_generated_spec : ∀ {A : Type} [CommRing A] (x : Sp A), ∃ φ : A →+* (Sp A).residueField x,
    spMap φ = (Sp A).fromSpecResidueField x ∧ Subfield.closure (Set.range φ) = ⊤ := by sorry
