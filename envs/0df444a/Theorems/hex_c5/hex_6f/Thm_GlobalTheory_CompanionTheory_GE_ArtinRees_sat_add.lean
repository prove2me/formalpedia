-- Prove2me | Theorems.hex_c5.hex_6f.Thm_GlobalTheory_CompanionTheory_GE_ArtinRees_sat_add
-- name    : GlobalTheory.CompanionTheory.GE.ArtinRees.sat_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T21:00:13.786098+00:00
-- url     : https://prove2.me/theorems/c56fc61c-f862-59ee-92f9-cf1293f75dbc
-- title:
--   Artin Rees: sat add
-- statement:
--   The Artin Rees construction uses the sat add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArtinReesSubobject.lean#L89-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArtinReesSubobject.lean#L89-L101

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecsMapArrow
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectPullbackSections
import Definitions.hex_0c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobject
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.ArtinRees
variable {X : Scheme.{0}} {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]

theorem GlobalTheory.CompanionTheory.GE.ArtinRees.sat_add (F : X.Modules) {V : X.Opens} (f : Γ(X, V)) (P : Submodule Γ(X, V) Γ(F, V))
    (y₁ y₂ : Γ(F, X.basicOpen f))
    (h₁ : ∃ (e : ℕ) (y' : Γ(F, V)), y' ∈ P ∧
      resF F (X.basicOpen_le f) y' = resO (X.basicOpen_le f) f ^ e • y₁)
    (h₂ : ∃ (e : ℕ) (y' : Γ(F, V)), y' ∈ P ∧
      resF F (X.basicOpen_le f) y' = resO (X.basicOpen_le f) f ^ e • y₂) :
    ∃ (e : ℕ) (y' : Γ(F, V)), y' ∈ P ∧
      resF F (X.basicOpen_le f) y' = resO (X.basicOpen_le f) f ^ e • (y₁ + y₂) := by sorry
