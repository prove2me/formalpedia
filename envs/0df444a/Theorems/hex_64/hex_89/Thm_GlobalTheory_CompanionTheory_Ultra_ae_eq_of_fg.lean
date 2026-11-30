-- Prove2me | Theorems.hex_64.hex_89.Thm_GlobalTheory_CompanionTheory_Ultra_ae_eq_of_fg
-- name    : GlobalTheory.CompanionTheory.Ultra.ae_eq_of_fg
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:03:22.148792+00:00
-- url     : https://prove2.me/theorems/64895190-2307-4ef8-a987-3eb5d015a8f6
-- title:
--   Ultra: ae eq of fg
-- statement:
--   The Ultra construction uses the ae eq of fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFiniteAffineCover.lean#L224-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFiniteAffineCover.lean#L224-L239

import Mathlib
import Definitions.hex_6a.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteAffineCover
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
open Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ultra
variable {ι : Type} (U : Ultrafilter ι)
variable {A : ι → Type} [∀ i, CommRing (A i)] {B : Type} [CommRing B]

theorem GlobalTheory.CompanionTheory.Ultra.ae_eq_of_fg [Algebra.FiniteType ℤ B] {h h' : ∀ i, B → A i} (hh : IsAEHom U h)
    (hh' : IsAEHom U h') (H : ∀ b, mk U (fun i => h i b) = mk U (fun i => h' i b)) :
    ∀ᶠ i in (U : Filter ι), h i = h' i := by sorry
