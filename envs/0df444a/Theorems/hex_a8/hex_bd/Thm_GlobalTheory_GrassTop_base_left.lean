-- Prove2me | Theorems.hex_a8.hex_bd.Thm_GlobalTheory_GrassTop_base_left
-- name    : GlobalTheory.GrassTop.base_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:34:45.118738+00:00
-- url     : https://prove2.me/theorems/a8bdc958-f03a-5286-9f01-7ee4ed3605cb
-- title:
--   Grass Top: base left
-- statement:
--   The Grass Top construction uses the base left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemGrassmannianRelationIdealSupMonomialSpan.lean#L101-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemGrassmannianRelationIdealSupMonomialSpan.lean#L101-L117

import Mathlib
import Definitions.hex_78.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RenVar
import Definitions.hex_16.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemGrassmannianRelationIdealSupMonomialSpan
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_9e.hex_d8.Thm_GlobalTheory_Specialise_Specializes_base_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
noncomputable section
open GlobalTheory GlobalTheory.GrassTop

theorem GlobalTheory.GrassTop.base_left (q : ℕ) (h : MvPolynomial (Bool × ℕ) ℝ) :
    h ∈ (J 0 q).restrictScalars ℝ ⊔ Submodule.span ℝ (basis 0 q) := by sorry
