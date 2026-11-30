-- Prove2me | Theorems.hex_5d.hex_86.Thm_UpperTheory_V_AlgebraTools_clifford
-- name    : UpperTheory.V.AlgebraTools.clifford
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:13:07.205679+00:00
-- url     : https://prove2.me/theorems/5d8667fd-8c4b-4db1-8ba9-2c721cb17a0e
-- title:
--   Algebra Tools: clifford
-- statement:
--   The Algebra Tools construction uses the clifford property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/Clifford.lean#L47-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/Clifford.lean#L47-L101

import Mathlib
import Definitions.hex_fc.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_Clifford
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix

theorem UpperTheory.V.AlgebraTools.clifford :
    ∀ (K G V : Type) [Field K] [Group G] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Representation K G V)
      (N : Subgroup G) [N.Normal], ρ.IsIrreducible → Representation.IsSemisimpleRepresentation (ρ.comp N.subtype) := by sorry
