-- Prove2me | Theorems.hex_78.hex_a5.Thm_GlobalTheory_T_proper_inf_ideal_sheaves
-- name    : GlobalTheory.T.proper_inf_ideal_sheaves
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:16:10.713218+00:00
-- url     : https://prove2.me/theorems/78a56778-6f91-585a-9fcf-ff1e3f058369
-- title:
--   T: proper inf ideal sheaves
-- statement:
--   The T construction uses the proper inf ideal sheaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperInfIdealSheavesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperInfIdealSheavesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ca.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperInfIdealSheaves
import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_27.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperInfIdealSheavesStatement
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

theorem GlobalTheory.T.proper_inf_ideal_sheaves : ∀ {X S : Scheme.{0}} (f : X ⟶ S) [IsSeparated f] [LocallyOfFiniteType f] (T₁ T₂ : X.IdealSheafData), IsProper (T₁.subschemeι ≫ f) → IsProper (T₂.subschemeι ≫ f) → IsProper ((T₁ ⊓ T₂).subschemeι ≫ f) := by sorry
