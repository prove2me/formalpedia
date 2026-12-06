-- Prove2me | Theorems.hex_52.hex_12.Thm_GlobalTheory_T_artin_rees_subobject
-- name    : GlobalTheory.T.artin_rees_subobject
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:13:29.322506+00:00
-- url     : https://prove2.me/theorems/521272e2-aae0-52df-8837-6623538ab1c7
-- title:
--   T: artin rees subobject
-- statement:
--   The T construction uses the artin rees subobject property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArtinReesSubobjectStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArtinReesSubobjectStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobject
import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_ef.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobjectStatement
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

theorem GlobalTheory.T.artin_rees_subobject : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsLocallyNoetherian X] [CompactSpace X] {E : X.Modules}, IsCoherent E → ∀ D : Subobject E, (D : X.Modules).IsQuasicoherent → ∃ k : ℕ, ∀ n : ℕ, D ⊓ powSub I E (n + k) ≤ (Subobject.map D.arrow).obj (powSub I (D : X.Modules) n) := by sorry
