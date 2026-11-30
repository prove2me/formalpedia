-- Prove2me | Theorems.hex_86.hex_56.Thm_GlobalTheory_residueField_spMap
-- name    : GlobalTheory.residueField_spMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:34:58.596598+00:00
-- url     : https://prove2.me/theorems/8656612c-3a14-47bf-aa11-47253bc06072
-- title:
--   Global Theory: residue Field sp Map
-- statement:
--   The Global Theory construction uses the residue Field sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueFieldGeneratedSpec.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueFieldGeneratedSpec.lean#L26-L37

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_e8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldGeneratedSpec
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
open GlobalTheory

theorem GlobalTheory.residueField_spMap {A : Type} [CommRing A] (x : Sp A) :
    ∃ φ : A →+* (Sp A).residueField x,
      spMap φ = (Sp A).fromSpecResidueField x ∧ Subfield.closure (Set.range φ) = ⊤ := by sorry
