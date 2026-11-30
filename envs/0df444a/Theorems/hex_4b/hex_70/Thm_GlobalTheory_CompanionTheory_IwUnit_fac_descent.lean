-- Prove2me | Theorems.hex_4b.hex_70.Thm_GlobalTheory_CompanionTheory_IwUnit_fac_descent
-- name    : GlobalTheory.CompanionTheory.IwUnit.fac_descent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:31:26.358539+00:00
-- url     : https://prove2.me/theorems/4b70e1fb-79c5-49ae-a641-57dbeec6ec03
-- title:
--   Iw Unit: fac descent
-- statement:
--   The Iw Unit construction uses the fac descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L37-L41

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {G : Type*} [Group G]

theorem GlobalTheory.CompanionTheory.IwUnit.fac_descent (θ : G →* G) {A B C P : Subgroup G} (hB : B ≤ P) (hC : C ≤ P) (hAP : A ⊓ P = ⊥)
    (hBC : B ⊓ C = ⊥) (tA : ∀ x ∈ A, θ x ∈ A) (tB : ∀ x ∈ B, θ x ∈ B) (tC : ∀ x ∈ C, θ x ∈ C)
    {a b c : G} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) (h : θ (a * b * c) = a * b * c) :
    θ a = a ∧ θ b = b ∧ θ c = c := by sorry
