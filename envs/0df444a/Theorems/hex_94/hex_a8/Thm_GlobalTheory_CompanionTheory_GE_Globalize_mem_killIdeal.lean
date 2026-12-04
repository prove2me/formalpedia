-- Prove2me | Theorems.hex_94.hex_a8.Thm_GlobalTheory_CompanionTheory_GE_Globalize_mem_killIdeal
-- name    : GlobalTheory.CompanionTheory.GE.Globalize.mem_killIdeal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:59:17.999488+00:00
-- url     : https://prove2.me/theorems/94a83327-645e-563a-a359-a0f182d03f63
-- title:
--   Globalize: mem kill Ideal
-- statement:
--   The Globalize construction uses the mem kill Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealPowerKillsSystem.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealPowerKillsSystem.lean#L43-L46

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_35.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherent
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_f1.hex_ea.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_QcqsPushforward
import Definitions.hex_10.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerKillsSystem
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Globalize
variable {X : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.GE.Globalize.mem_killIdeal {E : X.Modules} {D : Subobject E} {S : ℕ → Subobject E} {V : X.Opens}
    {a : Γ(X, V)} : a ∈ killIdeal D S V ↔ ∀ n, ∀ x ∈ secs D V, a • x ∈ secs (S n) V := by sorry
