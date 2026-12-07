-- Prove2me | Theorems.hex_81.hex_8b.Thm_GlobalTheory_T_finite_ellipticCharpoly_compact_section
-- name    : GlobalTheory.T.finite_ellipticCharpoly_compact_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:36:57.268951+00:00
-- url     : https://prove2.me/theorems/818bf1c4-1c23-57a6-aaa9-01debc306d14
-- title:
--   T: finite elliptic Charpoly compact section
-- statement:
--   The T construction uses the finite elliptic Charpoly compact section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEllipticCharpolyCompactSectionStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEllipticCharpolyCompactSectionStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEllipticCharpolyCompactSection
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_60.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEllipticCharpolyCompactSectionStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_ellipticCharpoly_compact_section : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (S : Set (Pl E)), IsSection S → ∀ C : ∀ w : Pl E, Set (GLw n w), (∀ w, IsCompact (C w)) → (∀ᶠ w in cofinite, C w ⊆ GlobalTheory.LFun.KGL w n) → {P : E[X] | P ∈ Ell E n ∧ ∀ w ∈ S, ∃ g ∈ C w, g.val.charpoly = atPl w P}.Finite := by sorry
