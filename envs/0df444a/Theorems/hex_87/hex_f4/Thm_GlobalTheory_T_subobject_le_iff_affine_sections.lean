-- Prove2me | Theorems.hex_87.hex_f4.Thm_GlobalTheory_T_subobject_le_iff_affine_sections
-- name    : GlobalTheory.T.subobject_le_iff_affine_sections
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:56:21.352957+00:00
-- url     : https://prove2.me/theorems/87f42651-1b73-5f26-8580-29c6442be9db
-- title:
--   T: subobject le iff affine sections
-- statement:
--   The T construction uses the subobject le iff affine sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubobjectLeIffAffineSectionsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubobjectLeIffAffineSectionsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_78.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSectionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.subobject_le_iff_affine_sections : ∀ {X : Scheme.{0}} {E : X.Modules} (S T : Subobject E), S ≤ T ↔ ∀ U : X.affineOpens, secs S (U : X.Opens) ⊆ secs T (U : X.Opens) := by sorry
