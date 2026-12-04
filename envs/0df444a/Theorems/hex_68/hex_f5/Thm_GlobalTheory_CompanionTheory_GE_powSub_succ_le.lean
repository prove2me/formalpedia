-- Prove2me | Theorems.hex_68.hex_f5.Thm_GlobalTheory_CompanionTheory_GE_powSub_succ_le
-- name    : GlobalTheory.CompanionTheory.GE.powSub_succ_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:14:21.585653+00:00
-- url     : https://prove2.me/theorems/68f577aa-fe51-552d-af04-e7542b296110
-- title:
--   GE: pow Sub succ le
-- statement:
--   The GE construction uses the pow Sub succ le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowSubSuccLe.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowSubSuccLe.lean#L49-L50

import Mathlib
import Definitions.hex_6a.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalFunctions
import Definitions.hex_67.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FinitenessStep
import Definitions.hex_d0.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
import Definitions.hex_0b.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FormalAlgebraisation_GEClosedProj
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}}
variable [X.Over (Spec (.of A))]

theorem GlobalTheory.CompanionTheory.GE.powSub_succ_le (E : X.Modules) (n : ℕ) : powSub I E (n + 1) ≤ powSub I E n := by sorry
