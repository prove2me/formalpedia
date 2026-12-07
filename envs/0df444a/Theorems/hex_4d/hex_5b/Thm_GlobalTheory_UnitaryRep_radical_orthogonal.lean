-- Prove2me | Theorems.hex_4d.hex_5b.Thm_GlobalTheory_UnitaryRep_radical_orthogonal
-- name    : GlobalTheory.UnitaryRep.radical_orthogonal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:59:38.207409+00:00
-- url     : https://prove2.me/theorems/4d5bc3e7-d95f-5f1c-973c-b5fc6865a883
-- title:
--   Unitary Rep: radical orthogonal
-- statement:
--   The Unitary Rep construction uses the radical orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormInvariantQuotientDefinite.lean#L10-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormInvariantQuotientDefinite.lean#L10-L46

import Mathlib
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_49.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormOrthogonalDecompositionStatement
import Definitions.hex_b4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrbitOrthogonalComplementStatement
import Definitions.hex_84.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianInvariantFormOrthogonalSplitStatement
import Definitions.hex_78.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormInvariantQuotientDefinite
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Topology
open GlobalTheory GlobalTheory.UnitaryRep

theorem GlobalTheory.UnitaryRep.radical_orthogonal : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (B : V → V → ℂ) (D : Submodule ℂ V),
    (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, B (x + y) z = B x z + B y z) →
    (∀ c : ℂ, ∀ x ∈ D, ∀ y ∈ D, B (c • x) y = c * B x y) →
    (∀ x ∈ D, ∀ y ∈ D, B y x = starRingEnd ℂ (B x y)) →
    (∀ x ∈ D, 0 ≤ (B x x).re) →
    ∀ x ∈ D, B x x = 0 → ∀ y ∈ D, B y x = 0 := by sorry
