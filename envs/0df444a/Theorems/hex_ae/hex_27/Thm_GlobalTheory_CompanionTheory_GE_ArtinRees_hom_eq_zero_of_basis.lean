-- Prove2me | Theorems.hex_ae.hex_27.Thm_GlobalTheory_CompanionTheory_GE_ArtinRees_hom_eq_zero_of_basis
-- name    : GlobalTheory.CompanionTheory.GE.ArtinRees.hom_eq_zero_of_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T21:00:47.377499+00:00
-- url     : https://prove2.me/theorems/ae27fa20-6fea-51fa-b309-325029a56ece
-- title:
--   Artin Rees: hom eq zero of basis
-- statement:
--   The Artin Rees construction uses the hom eq zero of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArtinReesSubobject.lean#L17-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArtinReesSubobject.lean#L17-L34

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
variable {X : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.GE.ArtinRees.hom_eq_zero_of_basis {M N : X.Modules} (φ : M ⟶ N) (P : X.Opens → Prop)
    (hP : ∀ (W : X.Opens) (x : X), x ∈ W → ∃ B, P B ∧ B ≤ W ∧ x ∈ B)
    (h : ∀ B, P B → ∀ s : Γ(M, B), φ.app B s = 0) : φ = 0 := by sorry
