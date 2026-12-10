-- Prove2me | Theorems.hex_64.hex_25.Thm_GlobalTheory_T_definiteUnitaryFinitePoints_exists_openCompact
-- name    : GlobalTheory.T.definiteUnitaryFinitePoints_exists_openCompact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T14:02:22.783549+00:00
-- url     : https://prove2.me/theorems/6425effc-6ea8-5b21-a79f-a5fdb3117123
-- title:
--   T: definite Unitary Finite Points exists open Compact
-- statement:
--   The T construction uses the definite Unitary Finite Points exists open Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DefiniteUnitaryFinitePointsExistsOpenCompactStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DefiniteUnitaryFinitePointsExistsOpenCompactStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a0.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteUnitaryFinitePointsExistsOpenCompact
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_d5.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteUnitaryFinitePointsExistsOpenCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame GlobalTheory.FrameAut
open scoped Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.definiteUnitaryFinitePoints_exists_openCompact : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), ∃ K : Subgroup (finU E n), IsOpen (K : Set (finU E n)) ∧ IsCompact (K : Set (finU E n)) := by sorry
