-- Prove2me | Theorems.hex_60.hex_9d.Thm_GlobalTheory_CompanionTheory_IwUnit_fac_unique
-- name    : GlobalTheory.CompanionTheory.IwUnit.fac_unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:14.95346+00:00
-- url     : https://prove2.me/theorems/609d010d-a158-5bd0-b46e-e117a9bad3a6
-- title:
--   Iw Unit: fac unique
-- statement:
--   The Iw Unit construction uses the fac unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L14-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L14-L35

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

theorem GlobalTheory.CompanionTheory.IwUnit.fac_unique {A B C P : Subgroup G} (hB : B ≤ P) (hC : C ≤ P) (hAP : A ⊓ P = ⊥) (hBC : B ⊓ C = ⊥)
    {a a' b b' c c' : G} (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (hc : c ∈ C)
    (hc' : c' ∈ C) (h : a * b * c = a' * b' * c') : a = a' ∧ b = b' ∧ c = c' := by sorry
