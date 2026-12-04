-- Prove2me | Theorems.hex_85.hex_1d.Thm_GlobalTheory_Proof_LatticeNormalFormUnipotent_exists_coord
-- name    : GlobalTheory.Proof.LatticeNormalFormUnipotent.exists_coord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:24:29.628456+00:00
-- url     : https://prove2.me/theorems/851d5cf6-5cea-5ccd-9629-47241edc2e6e
-- title:
--   Lattice Normal Form Unipotent: exists coord
-- statement:
--   The Lattice Normal Form Unipotent construction uses the exists coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L63-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L63-L87

import Mathlib
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LatticeNormalFormUnipotent
open GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect Module
variable {F Y : Type} [Field F] [AddCommGroup Y] [Module F Y] {c : ℕ}

theorem GlobalTheory.Proof.LatticeNormalFormUnipotent.exists_coord {X : Submodule F Y} {a : Fin c → Y} (h : IsFrame X a) :
    ∃ (p : Y →ₗ[F] X) (φ : Fin c → Y →ₗ[F] F), (∀ x : X, p x = x) ∧ (∀ i, p (a i) = 0) ∧
      (∀ i, ∀ x ∈ X, φ i x = 0) ∧ (∀ i j, φ i (a j) = if j = i then 1 else 0) ∧
      ∀ y, y = p y + ∑ i, φ i y • a i := by sorry
